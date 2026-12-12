/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-030-0069`), CC BY 4.0.
# Vinogradov's least quadratic non-residue conjecture

J. Cooper, *Combinatorial Problems I Like*.

The source asks whether the least quadratic *residue* modulo `p` is at most `p^ε`; read literally
this is trivial (`1` is always a residue), and the intended question is Vinogradov's conjecture on
the least quadratic *non-residue*. "At most `p^ε` for every `ε > 0`" is formalized with a constant:
for every `ε > 0` there is `C` such that every odd prime `p` has a non-residue `n` with
`1 ≤ n ≤ C p^ε`.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.AMR30Problem69Wanted

/-- Vinogradov's conjecture: for every `ε > 0` there is `C` such that every odd prime `p` has a
quadratic non-residue `n` with `0 < n ≤ C p^ε`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ C * (p : ℝ) ^ ε ∧ ¬ IsSquare (n : ZMod p)

-- Carried source audit `AMR-030-0069` (see the Moved/ record).
-- Moved from `OpenConjectures/NumberTheory/AMR30Problem69`.

/--
**Vinogradov's bound on the least quadratic non-residue (AMR 30, Problem 69), as a statement.**
The statement that for every real `ε > 0` there is a real `C` such that every odd prime `p` has a
positive integer `n ≤ C p^ε` whose residue modulo `p` is not a square (Vinogradov's conjecture on
the least quadratic non-residue, `conjecture`).

As of 7 December 2026, the Lean statement `conjecture_holds` is not proved in this library, where it
is a wanted theorem (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The cited
theorem assumes "the Generalized Riemann Hypothesis (GRH) for Dirichlet L-functions": under it,
Carneiro, Milinovich, Quesada-Herrera and Ramos (Math. Comp., published electronically
2 December 2025) prove that the least quadratic non-residue `n_p` modulo a prime `p` satisfies
`limsup n_p / (log p)² < 0.7615` as `p → ∞` (Theorem 1). Sutherland's record (read 7 December 2026)
reports a checked Lean proof (source archive sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc; Lean v4.33.1, Mathlib v4.33.1)
whose statements about Dirichlet L-functions, `LFunction_ne_zero_of_half_lt_re`,
`LFunction_eq_zero_re` and `LFunction_eq_zero_re_of_isPrimitive`, concern zeros with
`1 / 2 < s.re` or with `0 < s.re` and `s.re < 1`. That these statements give the cited hypothesis
is not proved here.

Source: E. Carneiro, M. B. Milinovich, E. Quesada-Herrera, A. P. Ramos, 'Fourier optimization, the
least quadratic non-residue, and the least prime in an arithmetic progression', Math. Comp.
(published electronically 2 December 2025), https://doi.org/10.1090/mcom/4154, and
arXiv:2404.08380v2, Theorem 1; hypothesis stated as 'the Generalized Riemann Hypothesis (GRH) for
Dirichlet L-functions', https://arxiv.org/abs/2404.08380; Exposition arXiv:2411.05095 (preprint,
unrefereed), Theorem 2 (n_p < (61/80) log² p under GRH, p large) and §5 recalling Ankeny 1952,
https://arxiv.org/abs/2411.05095; K. McGown, E. Treviño, 'The least quadratic non-residue'
(survey, 18 July 2019): Conjecture 2.5 (Vinogradov), Ankeny under GRH, Bach n_p ≤ 2 log² p,
https://campus.lakeforest.edu/trevino/SurveyLeastNonResidue.pdf; A. Sutherland (MIT), 'RH Lean
proof: verification files', https://math.mit.edu/~drew/grh/ (read 7 December 2026; page last
updated 2026-11-27 17:27 UTC), archived at
https://web.archive.org/web/20261128173007/https://math.mit.edu/~drew/grh/.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.AMR30Problem69Wanted
