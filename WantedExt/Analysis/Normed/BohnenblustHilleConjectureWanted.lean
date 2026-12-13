/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi

/-!
# Sharp real multilinear Bohnenblust–Hille constant conjecture

Records the Pellegrino–Teixeira sharp-constant conjecture $B_{\mathbb{R}, m} = 2^{1 - 1/m}$
for real multilinear forms on $(\ell_\infty^n)^m$ (optimization constant `26b`, a stronger
per-degree conjecture implying both uniform boundedness and $C_{26b} = \sup_{m \ge 1}
B_{\mathbb{R}, m} = 2$).
-/

@[expose] public section

namespace MathlibExt.Analysis.Normed.BohnenblustHilleConjectureWanted

open scoped BigOperators

/-- **Supremum norm of a real $m$-linear form on $(\ell_\infty^n)^m$.** Representing an $m$-linear
form $T : (\mathbb{R}^n)^m \to \mathbb{R}$ by its basis-coefficient array
$a_j = T(e_{j_1}, \dots, e_{j_m})$ for $j : \operatorname{Fin} m \to \operatorname{Fin} n$,
`multilinearLinftyNorm a` is
$\|T\| = \sup \{\left|\sum_j a_j \prod_{i=0}^{m-1} x^{(i)}_{j_i}\right| : \forall i, j,\
|x^{(i)}_j| \le 1\}$.
Because $[-1, 1]^{mn}$ is compact and nonempty and the multilinear polynomial is continuous, the
supremum is attained as a finite nonnegative real number. -/
noncomputable def multilinearLinftyNorm {m n : ℕ} (a : (Fin m → Fin n) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin m → Fin n → ℝ, (∀ i j, |x i j| ≤ 1) ∧
    r = |∑ j : Fin m → Fin n, a j * ∏ i : Fin m, x i (j i)|}

/-- **Sharp real multilinear Bohnenblust–Hille constant conjecture.** For all positive integers
$m, n \ge 1$ and every real $m$-linear form $T : (\mathbb{R}^n)^m \to \mathbb{R}$ with
standard-basis coefficients $a_j = T(e_{j_1}, \dots, e_{j_m})$,
$$\left(\sum_{j_1, \dots, j_m = 1}^n |a_{j_1, \dots, j_m}|^{2m / (m + 1)}\right)^{(m + 1) /
(2m)} \le 2^{1 - 1/m} \|T\|.$$

Combined with the lower bound $B_{\mathbb{R}, m} \ge 2^{1 - 1/m}$ of Diniz, Muñoz-Fernández,
Pellegrino and Seoane-Sepúlveda (2014), this statement is equivalent to the sharp per-degree
conjecture $B_{\mathbb{R}, m} = 2^{1 - 1/m}$ for every $m \ge 1$ (Pellegrino and Teixeira,
2018), which is strictly stronger than both uniform boundedness (the universality conjecture) and
$C_{26b} = \sup_{m \ge 1} B_{\mathbb{R}, m} = 2$ (which it implies). For $m = 2$ it
recovers Littlewood's $4/3$ inequality with sharp constant $\sqrt{2}$. As of 13 December 2026,
*Optimization Constants in Mathematics* (constant 26b, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`)
records only sublinear growth bounds in $m$ (such as $B_{\mathbb{R}, m} < 1.3 m^{0.365}$ for
$m \ge 14$, Cavalcante and Pellegrino 2019), and the conjecture remains open; this
`theorem_wanted` target neither proves nor assumes it.

Source: H. F. Bohnenblust and E. Hille, *On the absolute convergence of Dirichlet series*, Ann. of
Math. (2) **32**(3) (1931), 600–622; D. Diniz, G. A. Muñoz-Fernández, D. Pellegrino and
J. B. Seoane-Sepúlveda, *Lower bounds for the constants in the Bohnenblust–Hille inequality: the
case of real scalars*, Proc. Amer. Math. Soc. **142**(2) (2014), 575–580, arXiv:1111.3253;
D. M. Pellegrino and E. Teixeira, *Towards sharp Bohnenblust–Hille constants*, Commun. Contemp.
Math. **20**(3) (2018), 1750029, arXiv:1604.07595; W. V. Cavalcante and D. M. Pellegrino,
*Bohnenblust–Hille inequalities: analytical and computational aspects*, An. Acad. Bras. Ciênc.
**91** (2019), e20170398; D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization
Constants in Mathematics* (2026), constant 26b at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/26b.md. -/
public theorem_wanted bohnenblustHilleRealConjecture (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : (Fin m → Fin n) → ℝ) :
    (∑ j : Fin m → Fin n, |a j| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^
      (((m : ℝ) + 1) / (2 * (m : ℝ))) ≤
      (2 : ℝ) ^ (1 - 1 / (m : ℝ)) * multilinearLinftyNorm a

end MathlibExt.Analysis.Normed.BohnenblustHilleConjectureWanted
