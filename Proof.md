# Trees fixed by the square of the Catalan bijection A082358

**[holy-liu](https://github.com/holy-liu) · 31 December 2026**

Research note developed with OpenAI Codex. Preliminary, open to independent review.

## 1. Problem and answer

Let $F$ be the Catalan bijection [A082358](https://oeis.org/A082358) on rooted ordered full binary trees. Size counts internal vertices. Write $b_n$ for the number of trees of size $n$ fixed by $F^2$ and $d_n$ for the number of **orbits of exact length two** at that size.

Adam Alchalabi's [draft of 30 December 2026, p. 5](https://oeis.org/A402815/a402815.pdf#page=5) asks for a direct description of the trees fixed by the square, a recurrence and an explanation of the growth of the two-cycle count. Antti Karttunen also asks about a closed form in the [discussion of A402804](https://oeis.org/history?seq=A402804). We use the definition in that draft entry, with offset zero.

**Theorem.** The root decomposition in Section 3 is disjoint and exhaustive. It gives $b_0=1$, $b_1=1$, $b_2=2$, $b_3=0$ and, for $n\ge4$,

$$
\boxed{b_n=2b_{n-3}+\sum_{i=1}^{n-3} b_i b_{n-2-i}.}
$$

Let $Y(x)=\sum_{n\ge1} b_n x^n$ and $D(x)=\sum_{n\ge0} d_n x^n$. Then

$$
\begin{aligned}
Y(x)&=\frac{1-2x^3-\sqrt{1-8x^3-8x^4+4x^6}}{2x^2},\\
D(x)&=x^2(1+xY(x))+\frac{x^2}{2}\bigl(Y(x)^2-Y(x^2)\bigr).
\end{aligned}
$$

The square root has constant term one. Section 5 gives a finite binomial sum for each sequence. Section 6 proves

$$
d_n \sim C\,\rho^{-n}n^{-3/2},\qquad
\rho^{-1}\approx 2.238522029,\qquad C\approx 0.634458747.
$$

**Prior work.** Alchalabi's Theorem 1 and two corollaries already give the fixed trees of $F$, the identity between [A402815](https://oeis.org/A402815) and [A402810](https://oeis.org/A402810), and the separation of points of periods one and two. See also [Karttunen's revision history](https://oeis.org/history?seq=A402815). We use those results for context. The construction below derives the two-cycle formula directly from the action of $F$ on the new classes.

## 2. The map and a size test

Use $E$ for a leaf and $(x,y)$ for an ordered pair, so $|E|=0$ and $|(x,y)|=1+|x|+|y|$. In this note **nonempty** means different from $E$. The encoding $w(E)$ is the empty word and $w((x,y))=1w(x)0w(y)$. First return to height zero recovers the split. Thus trees of size $n$ are precisely the length-$2n$ block of [A014486](https://oeis.org/A014486), with index bounds given by [A014137](https://oeis.org/A014137) and [A014138](https://oeis.org/A014138) for $n\ge1$. At size zero there is just index zero.

The defining composition for $F$ is [A082356](https://oeis.org/A082356) followed by [reflection](https://oeis.org/A057163). The first map applies [A082352](https://oeis.org/A082352) at the root, then recurses on the resulting children. At a root with left child $E$, the local rule does nothing. At $((a,b),z)$ it gives $(a,(b,z))$, with a final swap if $a=E$. Reflection swaps the two transformed children. Consequently $F(E)=E$ and

$$
\begin{aligned}
 F((E,z)) &= (F(z),E),\\
 F(((E,b),z)) &= (E,F((b,z))),\\
 F(((a,b),z)) &= (F((b,z)),F(a))\qquad (a\ne E).
\end{aligned}
$$

All recursive calls reduce size. Each local rewrite preserves size, hence so does $F$. The inverse is [A082357](https://oeis.org/A082357). Its fixed points, square-fixed points and two-cycles are identical to those for $F$.

**Balance lemma.** Suppose $F((b,z))=(a,c)$, where $a\ne E$ and $|c|=|b|$. Then $b=E$.

Indeed if $b=(E,v)$ the output has empty left child. If $b=(u,v)$ with $u\ne E$, the output has right child $F(u)$, strictly smaller than $b$. These exhaust the nonempty possibilities. The condition $a\ne E$ matters.

## 3. A complete decomposition of the square-fixed trees

Let $\mathcal S$ be the class of nonempty trees fixed by $F^2$. Introduce the auxiliary class

$$
\mathcal T=\{b: F^2((b,E))=(E,b)\}.
$$

**Lemma.** We have the disjoint union

$$
\mathcal T=\{E\}\ \sqcup\ \{(u,E):u\in\mathcal S\}.
$$

**Proof.** The leaf qualifies directly. Suppose $b=(u,v)$. If $u=E$, applying $F$ twice to $(b,E)$ gives a tree with empty right child. This cannot equal $(E,b)$. For $u\ne E$ the first image is $(F((v,E)),F(u))$. The left child of this image is nonempty. To obtain an empty left child on the next step, the rules force $F((v,E))=(E,c)$ for some $c$. Thus $|c|=|v|$ and the second step requires

$$
 F((c,F(u)))=(u,v).
$$

The balance lemma gives $c=E$, hence $v=E$, and the last equation becomes $F^2(u)=u$. Conversely each such $u$ satisfies the defining test by direct substitution. $\square$

**Classification.** The members of $\mathcal S$ are exactly

| Family | Tree | Parameters | Size |
| --- | --- | --- | --- |
| Singleton | $(E,E)$ | none | $1$ |
| $L$ | $(E,F((b,E)))$ | $b\in\mathcal T$ | $2+\lvert b\rvert$ |
| $M$ | $((E,b),E)$ | $b\in\mathcal T$ | $2+\lvert b\rvert$ |
| $R$ | $((a,E),z)$ | $a,z\in\mathcal S$ | $2+\lvert a\rvert+\lvert z\rvert$ |

**Proof.** We distinguish the three input rules of Section 2.

1. For $(E,z)$ the first image is $(F(z),E)$. If $z=E$ we get the singleton. Otherwise the second image has empty left child only if $F(z)=(E,b)$. It then has right child $F((b,E))$. This says precisely $z=F((b,E))$ with $b\in\mathcal T$.
2. For $((E,b),z)$ the second image is $(F^2((b,z)),E)$. Equality forces $z=E$ and $b\in\mathcal T$.
3. For $((a,b),z)$ with $a\ne E$, write $F((b,z))=(c,d)$. The first image is $((c,d),F(a))$. The second must have nonempty left child, so $c\ne E$. The two equations are

$$
F((d,F(a)))=(a,b),\qquad F(c)=z.
$$

Comparing sizes in the first gives $|d|=|b|$. Applied to $F((b,z))=(c,d)$, the balance lemma gives $b=E$. Now $(c,d)=(F(z),E)$, so $z\ne E$ and the equations reduce to $F^2(a)=a$ and $F^2(z)=z$.

Conversely the rules show that the singleton is fixed, $F$ exchanges $L(b)$ and $M(b)$, and

$$
F(R(a,z))=R(F(z),F(a)).
$$

This proves sufficiency. The shapes distinguish all four families. The parameters of $M$ and $R$ can be read off directly. For $L$ applying $F$ recovers the matching $M$, so its parameter is unique as well. $\square$

## 4. Counting trees and orbits

The auxiliary class has series $1+xY(x)$. The table therefore gives

$$
Y=x+2x^2(1+xY)+x^2Y^2.
$$

Coefficient extraction gives the initial conditions and recurrence in Section 1. Solving the quadratic gives the displayed radical there, with its branch forced by $Y(0)=0$.

Each pair $L(b),M(b)$ is one two-cycle. To count the others, write $R(a,z)=R(a,F(c))$ with $c=F(z)\in\mathcal S$. Since $F$ is an involution on $\mathcal S$, this is a unique parametrization. The action in coordinates $(a,c)$ is simply $(a,c)\mapsto(c,a)$. The off-diagonal orbits are unordered pairs of distinct members of $\mathcal S$. Removing the diagonal from the ordered pairs gives $Y(x)^2-Y(x^2)$. This proves the claimed formula for $D$. In particular

$$
2D(x)=Y(x)-x-x^2Y(x^2).
$$

The diagonal together with the two exceptional fixed trees recovers Alchalabi's formula $1+x+x^2Y(x^2)$ for the ordinary fixed-point series.

## 5. An explicit finite sum

For $n\ge1$, take $j=n-1-3k-3r$ in each summand. Then

$$
\boxed{\displaystyle b_n=
\sum_{\substack{k,r\ge0\\0\le j\le k+1}}
\frac{1}{k+1}\binom{2k}{k}
\binom{2k+r}{r}\binom{k+1}{j}\,2^{r+j}.}
$$

To see this, unfold the unique decomposition as a plane tree of constructors. A binary node has weight two and represents $R$. A unary node has weight three and one of two types, $L((u,E))$ or $M((u,E))$. A terminal has weight one for the singleton or weight two for either $L(E)$ or $M(E)$.

Contract the $r$ unary nodes. The remaining full binary tree has $k$ internal nodes, $k+1$ leaves and Catalan count $\binom{2k}{k}/(k+1)$. A possibly empty unary chain goes immediately above each of its $2k+1$ vertices, including the root. Distributing the unary nodes gives $\binom{2k+r}{r}$ choices. Choose $j$ leaves of weight two and label all unary nodes and all those leaves independently in two ways. The total weight is $2k+3r+(k+1)+j=n$. All these choices are reversible.

For the exact two-cycle count set $d_0=d_1=0$. For $n\ge2$ use the finite sum above in

$$
d_n=
\begin{cases}
(b_n-b_{n/2-1})/2 & n\ge4\text{ even},\\
b_n/2 & \text{otherwise}.
\end{cases}
$$

For example $b_{10}=73$ and $b_4=3$, giving $35$ two-cycles of size ten. The subtraction applies only in the first case, so $d_2=1$.

## 6. Growth

Let $P(x)=1-8x^3-8x^4+4x^6$. There is a unique root $\rho$ in $(0,1/2)$ since $P(0)>0>P(1/2)$ and $P'(x)=-24x^2-32x^3+24x^5<0$ there. It is simple. If $P(z)=0$ with $|z|=s\le\rho$, then

$$
(1-2s^3)^2\le |1-2z^3|^2 = |4z^3(1+2z)|\le 4s^3(1+2s).
$$

This forces $P(s)\le0$, hence $s=\rho$. Equality in the last triangle inequality forces $z=\rho$. Thus there is no other root of equal or smaller modulus.

Here is a coefficient argument for the constant. Choose $R>\rho$ smaller than the modulus of every other root. On $|z|<R$ there is an analytic square root $H(z)$ of $P(z)/(1-z/\rho)$ with $H(0)=1$, since the quotient has a removable singularity and no zero there. Along the real interval it stays positive, so $H(\rho)=\sqrt{-\rho P'(\rho)}$. Write $H(z)=H(\rho)+(1-z/\rho)K(z)$ with $K$ analytic in the same disk.

For $m\ge1$ the binomial series and Stirling's formula give

$$
[z^m]\,(1-z)^{1/2}=-\frac{\binom{2m}{m}}{4^m(2m-1)}
\sim -\frac{1}{2\sqrt{\pi}\,m^{3/2}}.
$$

The coefficients for exponent $3/2$ are $O(m^{-5/2})$ by taking consecutive differences of the exact expression. The coefficients of $K(\rho z)$ decay exponentially by Cauchy's estimate on a circle of radius strictly between $1$ and $R/\rho$. Convolution preserves the $O(m^{-5/2})$ bound, as seen by splitting the index of the exponentially decaying factor at $m/2$.

For $n\ge2$, we have $b_n=-[z^{n+2}]\sqrt{P(z)}/2$. Applying the preceding estimates to the two terms in $H(z)\sqrt{1-z/\rho}$ gives

$$
b_n\sim\frac{\sqrt{-\rho P'(\rho)}}{4\rho^2\sqrt{\pi}}\,
\rho^{-n}n^{-3/2}.
$$

The diagonal correction in $2d_n$ grows at most on the scale $\rho^{-n/2}n^{-3/2}$ and is exponentially smaller. Therefore

$$
\boxed{\displaystyle
d_n\sim\frac{\sqrt{-\rho P'(\rho)}}{8\rho^2\sqrt{\pi}}\,
\rho^{-n}n^{-3/2}.}
$$

In particular the proportion of square-fixed trees that belong to a two-cycle tends to one.

## 7. Verification boundary

[Fixed.lean](Fixed.lean) defines the tree operations and proves the balance lemma, the auxiliary lemma and the full classification. [Count.lean](Count.lean) proves the action on the families and the recurrence at every size from four onward by a bijection of finite types. The starting values follow by inspection of the classes. The generating functions, the closed sum and the asymptotic estimates above are written mathematical proofs. The [verification guide](README.md) describes the separate checks against the integer permutations.
