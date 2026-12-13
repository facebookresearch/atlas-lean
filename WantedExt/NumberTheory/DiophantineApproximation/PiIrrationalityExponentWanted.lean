/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Pi.Irrational
public import MathlibExt.NumberTheory.DiophantineApproximation.IrrationalityExponent

/-!
# Conjecture that the irrationality exponent of $\pi$ equals two

Records the classical conjecture `Real.irrationalityExponent Real.pi = 2` (optimization constant
`7a`) as a `theorem_wanted` target.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DiophantineApproximation.PiIrrationalityExponentWanted

/-- **Conjecture that the irrationality exponent of $\pi$ equals two.** The irrationality
exponent $\mu(\pi)$ (`Real.irrationalityExponent Real.pi`, taken in $\mathbb{R}_{\ge 0}^\infty$ as
the supremum of all real $t$ for which $|\pi - r| < 1/\operatorname{den}(r)^t$ has infinitely many
rational solutions $r$) equals $2$.

Classically, Dirichlet's approximation theorem together with the irrationality of $\pi$
(`irrational_pi` in `Mathlib.Analysis.Real.Pi.Irrational`) gives $\mu(\pi) \ge 2$. As of
13 December 2026, *Optimization Constants in Mathematics* (constant 7a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the published upper bound
at most $7.103205334137\ldots$ (Zeilberger and Zudilin, 2020), the preprint upper bound at most
$7.101862832357$
(Bai, arXiv:2609.11276v2, 11 September 2026), and an unrefereed preprint with a claimed Lean 4
formalization of $\mu(\pi) = 2$ (OpenAI, 24 September 2026, pending independent replay). This
`theorem_wanted` target neither proves nor assumes the conjecture.

Source: L. G. P. Dirichlet, *Verallgemeinerung eines Satzes aus der Lehre von den Kettenbrüchen*,
Sitzungsber. Preuss. Akad. Wiss. (1842), 93–95; K. Mahler, *On the approximation of $\pi$*,
Nederl. Akad. Wetensch. Proc. Ser. A **56** (1953), 30–42; M. Waldschmidt, *Open Diophantine
problems*, Moscow Math. J. **4**(1) (2004), 245–305, https://doi.org/10.17323/1609-4514-2004-4-1-245-305;
D. Zeilberger and W. Zudilin, *The irrationality measure of $\pi$ is at most
$7.103205334137\ldots$*, Moscow J. Combin. Number Theory **9**(4) (2020), 407–419, arXiv:1912.06345;
Y. Bai, *The irrationality measure of $\pi$ is at most $7.101862832357$*, arXiv:2609.11276v2
(11 September 2026, preprint); OpenAI, *The irrationality exponent of $\pi$ is 2* (unrefereed
preprint and Lean formalization, 24 September 2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf;
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 7a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/7a.md. -/
public theorem_wanted pi_irrationalityExponent_eq_two :
    Real.irrationalityExponent Real.pi = 2

end MathlibExt.NumberTheory.DiophantineApproximation.PiIrrationalityExponentWanted
