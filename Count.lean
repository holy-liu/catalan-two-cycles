import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Fixed

/-!
# Counting the square-fixed trees by their root shapes

For size n+4 the alternatives are two copies of the size n+1 class
or a pair of nonempty square-fixed trees of total size n+2.
-/
namespace CatalanFix
open Tree
abbrev B (n : ℕ) := Level (F ∘ F) n

private lemma positive {n : ℕ} (t : B (n+1)) : t.val ≠ e := by
  intro h
  have hs := t.property.1
  rw [h,sz] at hs
  omega

private theorem posSize {t : Tree} (h : t ≠ e) : 0 < sz t := by
  cases t with
  | e => contradiction
  | p _ _ => simp

def L (b : Tree) := p e (F (p b e))
def M (b : Tree) := p (p e b) e
def R (a z : Tree) := p (p a e) z

theorem switch_M (b : Tree) : F (M b) = L b := F_mid b e
theorem switch_L {b : Tree} (h : tag b) : F (L b) = M b := by
  unfold tag at h
  unfold L M
  rw [F_left, h]

theorem switch_R {a z : Tree} (h : a ≠ e) :
    F (R a z) = R (F z) (F a) := by
  unfold R
  rw [F_right h,F_left]

/-- In these coordinates the last case is the ordinary transposition. -/
theorem swap_action {a c : Tree} (ha : a ≠ e) (hc : twice c) :
    F (R a (F c)) = R c (F a) := by
  rw [switch_R ha,show F (F c) = c from hc]

abbrev Parts (n : ℕ) :=
  B (n+1) ⊕ B (n+1) ⊕ (Σ i : Fin (n+1), B (i.val+1) × B (n-i.val+1))

private lemma tagChild {n : ℕ} (t : B (n+1)) : tag (p t.val e) :=
  (tag_iff _).mpr (Or.inr ⟨_,positive t,t.property.2,rfl⟩)

def pack (n : ℕ) : Parts n → B (n+4)
  | .inl t =>
    ⟨L (p t.val e),by simp only [L, sz, size_F, t.property.1]; omega,
      (twice_left _).mpr (Or.inr ⟨_,tagChild t,rfl⟩)⟩
  | .inr (.inl t) =>
    ⟨M (p t.val e),by simp only [M, sz, t.property.1]; omega,
      (twice_mid _ _).mpr ⟨rfl,tagChild t⟩⟩
  | .inr (.inr ⟨i,a,z⟩) =>
    ⟨R a.val z.val,by simp only [R, sz, a.property.1,z.property.1]; omega,
      (twice_right (positive a) _ _).mpr ⟨rfl,positive z,a.property.2,z.property.2⟩⟩

private lemma F_inj {x y : Tree} (h : F x = F y) : x = y := by
  simpa only [GF] using congrArg G h

theorem pack_injective (n : ℕ) : Function.Injective (pack n) := by
  rintro (u | u | ⟨i,a,z⟩) (v | v | ⟨j,c,w⟩) he
  all_goals
    have h := congrArg Subtype.val he
    simp only [pack, L, M, R] at h
  · have huv : u = v := Subtype.ext (Tree.p.inj (Tree.p.inj
      (F_inj (Tree.p.inj h).2)).1).1
    rw [huv]
  · cases h
  · cases h
  · cases h
  · have huv : u = v := Subtype.ext (Tree.p.inj
      (Tree.p.inj (Tree.p.inj h).1).2).1
    rw [huv]
  · cases (Tree.p.inj (Tree.p.inj h).1).2
  · cases h
  · cases (Tree.p.inj (Tree.p.inj h).1).2
  · have hac := (Tree.p.inj (Tree.p.inj h).1).1
    have hi := congrArg sz hac
    rw [a.property.1, c.property.1] at hi
    have hij : i = j := Fin.ext (Nat.succ.inj hi)
    subst j
    have e1 : a = c := Subtype.ext hac
    have e2 : z = w := Subtype.ext (Tree.p.inj h).2
    rw [e1,e2]

theorem pack_surjective (n : ℕ) : Function.Surjective (pack n) := by
  rintro ⟨t,hs,h⟩
  change twice t at h
  match t with
  | e => rw [sz] at hs; omega
  | p e z =>
    rcases (twice_left z).mp h with rfl | ⟨b,hb,rfl⟩
    · simp only [sz] at hs; omega
    simp only [sz,size_F] at hs
    rcases (tag_iff b).mp hb with rfl | ⟨u,_,hu,rfl⟩
    · simp only [sz] at hs; omega
    simp only [sz] at hs
    exact ⟨.inl ⟨u,by omega,hu⟩,Subtype.ext rfl⟩
  | p (p e b) z =>
    obtain ⟨rfl,hb⟩ := (twice_mid b z).mp h
    rcases (tag_iff b).mp hb with rfl | ⟨u,_,hu,rfl⟩
    · simp only [sz] at hs; omega
    simp only [sz] at hs
    exact ⟨.inr (.inl ⟨u,by omega,hu⟩),Subtype.ext rfl⟩
  | p (p (p u v) b) z =>
    obtain ⟨rfl,hz,ha2,hz2⟩ := (twice_right (a := p u v) (by simp) b z).mp h
    have hzp := posSize hz
    simp only [sz] at hs
    let i : Fin (n+1) := ⟨sz u + sz v,by omega⟩
    have hsz : sz z = n - i.val + 1 := by dsimp [i]; omega
    exact ⟨.inr (.inr ⟨i,⟨p u v,rfl,ha2⟩,⟨z,hsz,hz2⟩⟩),Subtype.ext rfl⟩

/-- A recurrence for A402810 valid at every index from four onward. -/
theorem recurrence (n : ℕ) :
    A402810 (n+4) = 2 * A402810 (n+1) +
      ∑ i : Fin (n+1), A402810 (i.val+1) * A402810 (n-i.val+1) := by
  have h := (Fintype.card_of_bijective
    (show Function.Bijective (pack n) from ⟨pack_injective n,pack_surjective n⟩)).symm
  unfold Parts at h
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod] at h
  rw [Nat.two_mul, Nat.add_assoc]
  exact h

#print axioms recurrence
#print axioms swap_action
#print axioms switch_L
#print axioms switch_M

end CatalanFix
