# Two-cycles of a Catalan bijection

**[Read the proof](Proof.md)** · [Tree classification in Lean](Fixed.lean) · [Counting theorem in Lean](Count.lean) · [Independent checks](verify.py)

[holy-liu](https://github.com/holy-liu) · 31 December 2026 · Developed with OpenAI Codex · Research note awaiting independent review

Which ordered binary trees return to their starting position after two applications of [OEIS A082358](https://oeis.org/A082358)? We give a recursive classification and count the orbits of exact length two.

The problem appears under *Further work* on page 5 of [Adam Alchalabi's 30 December draft](https://oeis.org/A402815/a402815.pdf#page=5). Antti Karttunen also asks about closed forms in the [A402804 discussion](https://oeis.org/history?seq=A402804). Alchalabi's proof of the original [A402815](https://oeis.org/history?seq=A402815) conjecture is prior work. The theorem `karttunen` here is a formal check of that background result.

## Results

Write $b_n$ for the number of trees fixed by the square, [A402810](https://oeis.org/A402810), and $d_n$ for the number of two-cycles, [A402804](https://oeis.org/history?seq=A402804).

* The square-fixed trees split into a singleton, two families exchanged by the map and a family of ordered pairs on which the map acts by swapping coordinates.
* The counts start at $b_0,b_1,b_2,b_3=1,1,2,0$. For $n\ge4$ they satisfy

$$
b_n=2b_{n-3}+\sum_{i=1}^{n-3} b_i b_{n-2-i}.
$$

* The [note](Proof.md) gives both algebraic generating functions, a finite sum of binomial coefficients and the asymptotic $d_n\sim C\rho^{-n}n^{-3/2}$ with $C\approx0.634459$ and $1/\rho\approx2.238522$.

| Internal vertices | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 20 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Fixed by the square | 2 | 0 | 3 | 8 | 4 | 12 | 44 | 48 | 73 | 120472 |
| Fixed by the map | 0 | 0 | 1 | 0 | 2 | 0 | 2 | 0 | 3 | 48 |
| Two-cycles | 1 | 0 | 1 | 4 | 1 | 6 | 22 | 24 | 35 | 60212 |

## Reproduce the Lean checks

The files use Lean 4.33.1 with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In a Lean environment with this Mathlib revision built or cached, put this directory and the dependency build directories on `LEAN_PATH`. Run in this directory.

```sh
lean -j 1 -o Fixed.olean Fixed.lean
lean -j 1 -o Count.olean Count.lean
leanchecker --verbose Fixed
leanchecker --verbose Count
```

With Lake and the supplied project files you can instead run `lake update`, `lake exe cache get` and `lake build`, then `lake env leanchecker --verbose Fixed` and `lake env leanchecker --verbose Count`. The recorded runs used the direct commands above.

| File | Statements | Records |
| --- | --- | --- |
| [Fixed.lean](Fixed.lean) | Map and inverse, finite levels, balance, tag lemma, three root tests for the square | [Axiom report](Fixed.log) · [Replay](Fixed.replay) |
| [Count.lean](Count.lean) | Exchange and swap actions, packing bijection, recurrence for all indices $n+4$ | [Axiom report](Count.log) · [Replay](Count.replay) |

The formal statements use ordered binary trees. They do not assume empirical OEIS values. The translation from the published definitions to tree operations, the generating function manipulations, the finite sum and the asymptotic analysis are explained in the written proof.

## Independent checks

Run `python verify.py` with Python 3.10 or later, without optimization. The program enumerates all 23,714 trees through size ten, tests both inverses, counts the exact two-cycles, and compares the finite sum with the recurrence through size 100.

The optional command `python verify.py --online` also compares all ranks from 0 through 23,713 with the four OEIS tables for [A082358](https://oeis.org/A082358/b082358.txt), [A082357](https://oeis.org/A082357/b082357.txt), [A402802](https://oeis.org/A402802/b402802.txt) and [A402801](https://oeis.org/A402801/b402801.txt). The [run log](verify.log) includes the SHA-256 of each retrieved file. Changes in these external files may change those digests.

[SHA256SUMS](SHA256SUMS) covers all distributed files except the manifest itself. This repository is an independent contribution. Its publication does not imply acceptance by the OEIS or endorsement by the cited authors.
