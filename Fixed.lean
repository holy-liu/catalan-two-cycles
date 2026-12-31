import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Fixed trees for OEIS A082358 and its square

Size counts internal vertices. Definitions use the root rules for A082352 and
A082351, the top-down and bottom-up schemes, and ordinary mirror reflection.
-/
namespace CatalanFix

inductive Tree where
  | e : Tree
  | p : Tree → Tree → Tree
  deriving DecidableEq

open Tree

@[simp] def sz : Tree → ℕ
  | e => 0
  | p a b => sz a + sz b + 1

@[simp] def mirror : Tree → Tree
  | e => e
  | p a b => p (mirror b) (mirror a)

/-- The children after the local A082352 operation. -/
def splitRoot : Tree → Tree → Tree × Tree
  | e, z => (e,z)
  | p e b, z => (p b z,e)
  | p (p u v) b, z => (p u v,p b z)

/-- Local operation A082351. -/
def glue : Tree → Tree → Tree
  | e, z => p e z
  | p b z, e => p (p e b) z
  | p u v, p b z => p (p (p u v) b) z

lemma weight (a b : Tree) :
    sz (splitRoot a b).1 + sz (splitRoot a b).2 = sz a + sz b := by
  match a with
  | e => rfl
  | p e c => simp [splitRoot]; omega
  | p (p u v) c => simp [splitRoot]; omega

lemma glue_split (a b : Tree) :
    glue (splitRoot a b).1 (splitRoot a b).2 = p a b := by
  match a with
  | e => rfl
  | p e c => rfl
  | p (p u v) c => rfl

def top : Tree → Tree
  | e => e
  | p a b => p (top (splitRoot a b).1) (top (splitRoot a b).2)
termination_by t => sz t
decreasing_by all_goals have := weight a b; simp only [sz]; omega

def bottom : Tree → Tree
  | e => e
  | p a b => glue (bottom a) (bottom b)

/-- OEIS A082358. -/
def F (t : Tree) := mirror (top t)

/-- OEIS A082357. -/
def G (t : Tree) := bottom (mirror t)

@[simp] lemma F_e : F e = e := by simp [F, top]
lemma F_root (a b : Tree) :
    F (p a b) = p (F (splitRoot a b).2) (F (splitRoot a b).1) := by
  unfold F
  rw [top, mirror]

lemma G_root (a b : Tree) : G (p a b) = glue (G b) (G a) := rfl

@[simp] lemma F_left (z : Tree) : F (p e z) = p (F z) e := by
  rw [F_root]; simp [splitRoot]

@[simp] lemma F_mid (b z : Tree) : F (p (p e b) z) = p e (F (p b z)) := by
  rw [F_root]; simp [splitRoot]

lemma F_right {a : Tree} (ha : a ≠ e) (b z : Tree) :
    F (p (p a b) z) = p (F (p b z)) (F a) := by
  cases a with
  | e => contradiction
  | p u v => rw [F_root]; rfl

@[simp] theorem size_F (t : Tree) : sz (F t) = sz t := by
  match t with
  | e => simp
  | p a b =>
    rw [F_root, sz, size_F (splitRoot a b).2, size_F (splitRoot a b).1, sz]
    have := weight a b
    omega
termination_by sz t
decreasing_by all_goals have := weight a b; simp only [sz]; omega

@[simp] theorem GF (t : Tree) : G (F t) = t := by
  match t with
  | e => rw [F_e]; rfl
  | p a b =>
    rw [F_root, G_root, GF (splitRoot a b).1, GF (splitRoot a b).2, glue_split]
termination_by sz t
decreasing_by all_goals have := weight a b; simp only [sz]; omega

lemma F_glue (a b : Tree) : F (glue a b) = p (F b) (F a) := by
  match a,b with
  | e, z => simp [glue]
  | p u v, e => simp [glue]
  | p u v, p b z => exact F_right (by simp) b z

@[simp] theorem FG (t : Tree) : F (G t) = t := by
  induction t with
  | e => exact F_e
  | p x y ix iy => rw [G_root, F_glue, ix, iy]

lemma nonempty_F {t : Tree} (ht : t ≠ e) : F t ≠ e := by
  intro eq
  apply ht
  rw [← GF t, eq]
  rfl

/-- If the new left child is nonempty, balance forces a leaf on the old left. -/
theorem balance {b z a c : Tree} (h : F (p b z) = p a c)
    (ha : a ≠ e) (hc : sz c = sz b) : b = e := by
  match b with
  | e => rfl
  | p e d =>
    rw [F_mid] at h
    exact (ha (Tree.p.inj h).1.symm).elim
  | p (p u v) d =>
    rw [F_right (by simp)] at h
    have h' := congrArg sz (Tree.p.inj h).2
    simp only [size_F, sz] at h' hc
    omega

def wrap (a : Tree) := p (p a e) (F a)

theorem wrap_fixed {a : Tree} (ha : a ≠ e) (h : F (F a) = a) :
    F (wrap a) = wrap a := by
  unfold wrap
  rw [F_right ha, F_left, h]

theorem classify {t : Tree} (h : F t = t) :
    t = e ∨ t = p e e ∨ ∃ a, a ≠ e ∧ F (F a) = a ∧ t = wrap a := by
  match t with
  | e => exact .inl rfl
  | p e z =>
    rw [F_left] at h
    exact .inr (.inl (by rw [← (Tree.p.inj h).2]))
  | p (p e b) z =>
    rw [F_mid] at h
    cases (Tree.p.inj h).1
  | p (p (p u v) b) z =>
    have ha : p u v ≠ e := by simp
    rw [F_right ha] at h
    obtain ⟨h1,h2⟩ := Tree.p.inj h
    have hb := balance h1 ha rfl
    subst b
    subst z
    rw [F_left] at h1
    exact .inr (.inr ⟨_, ha, (Tree.p.inj h1).1, rfl⟩)

/- Size levels are finite by an embedding into an optional pair of smaller trees. -/
abbrev Small (n : ℕ) := {t : Tree // sz t ≤ n}

private def stepDown (n : ℕ) : Small (n+1) → Option (Small n × Small n)
  | ⟨e,_⟩ => none
  | ⟨p a b,h⟩ =>
    some (⟨a,by simp only [sz] at h; omega⟩, ⟨b,by simp only [sz] at h; omega⟩)

private lemma stepDown_inj (n : ℕ) : Function.Injective (stepDown n) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  cases x <;> cases y <;> simp [stepDown, Prod.mk.injEq]

@[instance_reducible] private noncomputable def smallFinite : (n : ℕ) → Fintype (Small n)
  | 0 => Fintype.ofInjective (fun _ => ()) (by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ _
      cases x <;> cases y <;> first | rfl | (simp only [sz] at hx hy; omega))
  | n+1 => by
      letI := smallFinite n
      exact Fintype.ofInjective (stepDown n) (stepDown_inj n)

abbrev Level (f : Tree → Tree) (n : ℕ) := {t : Tree // sz t = n ∧ f t = t}

noncomputable instance levelFinite (f : Tree → Tree) (n : ℕ) :
    Fintype (Level f n) := by
  letI := smallFinite n
  exact Fintype.ofInjective (fun t : Level f n => (⟨t.1,t.2.1.le⟩ : Small n))
    (by intro t u h; exact Subtype.ext (congrArg (fun v : Small n => v.val) h))

noncomputable def count (f : Tree → Tree) (n : ℕ) := Fintype.card (Level f n)
noncomputable def A402815 := count F
noncomputable def A402810 := count (F ∘ F)

def unwrap : Tree → Tree
  | p (p a _) _ => a
  | _ => e

lemma wrap_size (a : Tree) : sz (wrap a) = 2 * (sz a + 1) := by
  simp only [wrap, sz, size_F]; omega

lemma shape {n : ℕ} (hn : 1 ≤ n) (t : Level F (2 * (n+1))) :
    (sz (unwrap t.1) = n ∧ F (F (unwrap t.1)) = unwrap t.1) ∧
    wrap (unwrap t.1) = t.1 := by
  obtain ⟨x,hs,hf⟩ := t
  rcases classify hf with h | h | ⟨a,_,ha,h⟩
  · rw [h,sz] at hs; omega
  · rw [h,sz,sz] at hs; omega
  · subst x
    rw [wrap_size] at hs
    exact ⟨⟨show sz a = n by omega, ha⟩,rfl⟩

def fixedEquiv (n : ℕ) (hn : 1 ≤ n) :
    Level (F ∘ F) n ≃ Level F (2 * (n+1)) where
  toFun t := ⟨wrap t.1, by rw [wrap_size,t.2.1],
    wrap_fixed (by intro h; have hs := t.2.1; rw [h,sz] at hs; omega) t.2.2⟩
  invFun t := ⟨unwrap t.1,(shape hn t).1⟩
  left_inv _ := rfl
  right_inv t := Subtype.ext (shape hn t).2

/-- Karttunen's conjecture, including finiteness and equality of cardinalities. -/
theorem karttunen (n : ℕ) (hn : 1 ≤ n) :
    A402815 (2 * (n+1)) = A402810 n :=
  Fintype.card_congr (fixedEquiv n hn).symm

theorem no_other_sizes {t : Tree} (ht : F t = t) (hs : 2 ≤ sz t) :
    ∃ n : ℕ, 1 ≤ n ∧ sz t = 2 * (n+1) := by
  rcases classify ht with h | h | ⟨a,ha,_,h⟩
  · rw [h,sz] at hs; omega
  · rw [h,sz,sz] at hs; omega
  · subst t
    exact ⟨sz a,by cases a <;> simp_all [sz],wrap_size a⟩

lemma inverse_fixed {t : Tree} : G t = t ↔ F t = t := by
  constructor
  · intro h; exact (congrArg F h).symm.trans (FG t)
  · intro h; exact (congrArg G h).symm.trans (GF t)

lemma inverse_square {t : Tree} : G (G t) = t ↔ F (F t) = t := by
  constructor
  · intro h; simpa only [FG] using (congrArg F (congrArg F h)).symm
  · intro h; simpa only [GF] using (congrArg G (congrArg G h)).symm

/- A classification of the trees fixed by the square. -/
def twice (t : Tree) : Prop := F (F t) = t

def tag (b : Tree) : Prop := F (F (p b e)) = p e b

lemma tag_iff (b : Tree) :
    tag b ↔ b = e ∨ ∃ u, u ≠ e ∧ twice u ∧ b = p u e := by
  constructor
  · intro h
    unfold tag at h
    match b with
    | e => exact Or.inl rfl
    | p e d =>
      rw [F_mid,F_left] at h
      cases (Tree.p.inj h).2
    | p (p i j) d =>
      have hu : p i j ≠ e := by simp
      rw [F_right hu] at h
      generalize hD : F (p d e) = w at h
      match w with
      | e => exact (nonempty_F (by simp) hD).elim
      | p e c =>
        rw [F_mid] at h
        have hc := (Tree.p.inj h).2
        have hw := congrArg sz hD
        simp only [size_F,sz] at hw
        have hc0 := balance hc hu (by omega)
        subst c
        have hd : d = e := by
          cases d with
          | e => rfl
          | p a b => simp only [sz] at hw; omega
        subst d
        rw [F_left] at hc
        exact Or.inr ⟨_,hu,(Tree.p.inj hc).1,rfl⟩
      | p (p i' j') c =>
        rw [F_right (by simp)] at h
        exact (nonempty_F (by simp) (Tree.p.inj h).1).elim
  · rintro (rfl | ⟨u,hu,h,rfl⟩)
    · simp [tag]
    · unfold tag
      unfold twice at h
      rw [F_right hu,F_left,F_e,F_mid,F_left,h]

/-- First nontrivial root shape. -/
theorem twice_left (z : Tree) :
    twice (p e z) ↔ z = e ∨ ∃ b, tag b ∧ z = F (p b e) := by
  unfold twice
  rw [F_left]
  constructor
  · intro h
    generalize hw : F z = w at h
    match w with
    | e => rw [F_left] at h; exact Or.inl (Tree.p.inj h).2.symm
    | p e b =>
      rw [F_mid] at h
      have h' := (Tree.p.inj h).2
      exact Or.inr ⟨b,by unfold tag; rw [h',hw],h'.symm⟩
    | p (p i j) b =>
      rw [F_right (by simp)] at h
      exact (nonempty_F (by simp) (Tree.p.inj h).1).elim
  · rintro (rfl | ⟨b,h,rfl⟩)
    · simp
    · unfold tag at h
      rw [h,F_mid]

theorem twice_mid (b z : Tree) :
    twice (p (p e b) z) ↔ z = e ∧ tag b := by
  unfold twice
  rw [F_mid,F_left,Tree.p.injEq]
  constructor
  · rintro ⟨h,rfl⟩; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨h,rfl⟩

theorem twice_right {a : Tree} (ha : a ≠ e) (b z : Tree) :
    twice (p (p a b) z) ↔ b = e ∧ z ≠ e ∧ twice a ∧ twice z := by
  unfold twice
  rw [F_right ha]
  constructor
  · intro h
    generalize hw : F (p b z) = w at h
    match w with
    | e => exact (nonempty_F (by simp) hw).elim
    | p e d => rw [F_mid] at h; cases (Tree.p.inj h).1
    | p (p i j) d =>
      have hc : p i j ≠ e := by simp
      rw [F_right hc] at h
      obtain ⟨hl,hr⟩ := Tree.p.inj h
      have hd := congrArg sz hl
      simp only [sz,size_F] at hd
      have hb := balance hw hc (by omega)
      subst b
      rw [F_left] at hw
      obtain ⟨hz,he⟩ := Tree.p.inj hw
      subst d
      rw [F_left] at hl
      refine ⟨rfl,?_,(Tree.p.inj hl).1,by rw [hz,hr]⟩
      intro h0
      rw [h0,F_e] at hz
      cases hz
  · rintro ⟨rfl,hz,ha2,hz2⟩
    rw [F_left,F_right (nonempty_F hz),F_left,ha2,hz2]

#print axioms karttunen
#print axioms no_other_sizes
#print axioms inverse_fixed
#print axioms inverse_square
#print axioms tag_iff
#print axioms twice_left
#print axioms twice_mid
#print axioms twice_right

end CatalanFix
