/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Established bounds for the Dirichlet subconvexity exponent
-/
module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.LSeries.DirichletSubconvexity

@[expose] public section

namespace MathlibExt.NumberTheory.DirichletSubconvexity

/-- **Burgess's bound for Dirichlet central values.** The number $3/16$ is an admissible
conductor-aspect exponent for primitive Dirichlet characters: for every $\varepsilon > 0$ there are
a real number $C > 0$ and a natural number $Q$ such that for every positive integer $q \ge Q$ and
every primitive Dirichlet character $\chi$ modulo $q$, the analytically continued Dirichlet
$L$-function satisfies $|L(1/2, \chi)| \le C q^{3/16 + \varepsilon}$.

Source: Petrow and Young, *The Weyl bound for Dirichlet L-functions of
cube-free conductor*, Annals of Mathematics 192 (2020), introduction equation
(1.2), quoting Burgess's 1963 theorem. -/
public theorem_wanted burgessThreeSixteenths_admissible :
    IsDirichletSubconvexityExponent ((3 : ℝ) / 16)

/-- **The Dirichlet subconvexity exponent is at most 3/16.** The conductor-aspect Dirichlet
subconvexity exponent, an extended real number, is at most $3/16$.

Source: teorth/optimizationproblems `constants/62b.md`, commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, citing Burgess (1963) through
Petrow--Young (2020). -/
public theorem_wanted dirichletSubconvexityExponent_le_threeSixteenths :
    dirichletSubconvexityExponent ≤ (((3 : ℝ) / 16 : ℝ) : EReal)

/-- **Petrow–Young Weyl bound for central values.** The number $1/6$ is a central-value exponent
on the set of cube-free levels, the natural numbers $q > 0$ such that $p^3$ does not divide $q$
for any prime $p$: for every $\varepsilon > 0$ there are a real number $C > 0$ and a natural
number $Q$ such that for every cube-free $q \ge Q$ and every primitive Dirichlet character $\chi$
modulo $q$, the analytically continued Dirichlet $L$-function satisfies
$|L(1/2, \chi)| \le C q^{1/6 + \varepsilon}$.

Source: Petrow and Young, *The Weyl bound for Dirichlet L-functions of
cube-free conductor*, Annals of Mathematics 192 (2020), abstract and
introduction. -/
public theorem_wanted petrowYoungCubeFreeOneSixth_admissible :
    IsCentralValueExponentOn {q | q.IsPowerFree 3} ((1 : ℝ) / 6)

/-- **Conductor-aspect Generalized Lindelöf conjecture for Dirichlet $L$-functions.** The
conductor-aspect Dirichlet subconvexity exponent `dirichletSubconvexityExponent` (an extended real
number) equals $0$: for every $\varepsilon > 0$ there are $C > 0$ and $Q$ such that
$|L(1/2, \chi)| \le C q^{\varepsilon}$ for every integer $q \ge Q$ and every primitive
Dirichlet character $\chi$ modulo $q$.

Because `dirichletSubconvexityExponent` is defined in `EReal` as the infimum of admissible
nonnegative exponents (so the empty set has infimum $+\infty \ne 0$) and
`dirichletSubconvexityExponent_nonneg` is proved in
`MathlibExt.NumberTheory.LSeries.DirichletSubconvexity`, equality with $0$ is non-vacuous. As of
13 December 2026, *Optimization Constants in Mathematics* (constant 62b, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the refereed range
$0 \le C_{62b} \le 1/6$ (Petrow and Young, 2023) and notes that GRH implies the Generalized
Lindelöf Hypothesis ($C_{62b} = 0$, Lamzouri–Li–Soundararajan, arXiv:1309.3595v3), together with
Levent Alpöge's unrefereed claimed Lean 4 formalization of GRH for Dirichlet $L$-functions
(20 November 2026) and external kernel-check reports on that GRH development by the Lean FRO and
Mathlib Initiative (21 November 2026) and A. Sutherland (updated 27 November 2026). This
`theorem_wanted` target neither proves nor assumes the statement.

Source: I. Petrow and M. P. Young, *The fourth moment of Dirichlet $L$-functions along a coset
and the Weyl bound*, Duke Math. J. **172**(10) (2023), 1879–1960,
https://doi.org/10.1215/00127094-2022-0069; Y. Lamzouri, X. Li and K. Soundararajan, *Conditional
bounds for the least quadratic non-residue and related problems*, arXiv:1309.3595v3 (2016), §1.3;
L. Alpöge, announcement of a Lean formalization of the Riemann hypothesis and GRH (20 November
2026), https://alpo.ge/remark.pdf; Lean FRO and Mathlib Initiative, *Lean verification of the
Riemann Hypothesis* (21 November 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/; A. Sutherland, *RH Lean
proof: verification files* (updated 27 November 2026), https://math.mit.edu/~drew/grh/; D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026), constant
62b at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/62b.md. -/
public theorem_wanted dirichletSubconvexityExponent_eq_zero :
    dirichletSubconvexityExponent = (0 : EReal)

end MathlibExt.NumberTheory.DirichletSubconvexity
