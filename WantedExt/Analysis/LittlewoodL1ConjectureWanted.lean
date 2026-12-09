/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Littlewood L1 conjecture
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.LittlewoodL1ConjectureWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-4019`), CC BY 4.0 (Research Problems in Function Theory,
Problem 4.19). -/

open scoped BigOperators in
/-- Littlewood conjecture ([AMR-022-4019], Research Problems in Function
Theory, Problem 4.19): there exists an absolute constant `c > 0` such that
for every `k` and every distinct positive integers `n₁, …, nₖ`, the
integral of `|∑ i, cos (nᵢ * x)|` over `[0, 2π]` exceeds `c * log k`.
The source prints `cos (n₁ x)` in the sum; this is read as `cos (nᵢ x)`.
The source's Update 4.19 records that Konyagin and McGehee--Pigno--Smith
independently proved the conjecture. -/
def conjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → ∀ n : Fin k → ℕ,
    (∀ i, 0 < n i) → Function.Injective n →
    c * Real.log (k : ℝ) < ∫ x in (0 : ℝ)..(2 * Real.pi), |∑ i, Real.cos ((n i : ℝ) * x)|

-- Carried source audit `AMR-022-4019` (see the Moved/ record).

/--
Resolved true: Hayman-Lingham Problem 4.19 (printed with the n_1-for-n_i typo) and Update 4.19:
solved independently by Konyagin and by McGehee-Pigno-Smith. Encyclopedia of Mathematics
confirms the exponential-sum form int |sum_k e^{i m_k x}| > C log n was settled affirmatively by
both in 1981. The cosine form follows: sum cos(n_i x) = (1/2) sum over 2k distinct frequencies
+-n_i, so the integral is >= (C/2) log(2k); strict '>' with k=1 holds since log 1 = 0 < 4. Lean
has c>0 existential, all k>0, injective positive n. Polarity holds. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source:
Hayman-Lingham, Research Problems in Function Theory, Problem 4.19 and Update 4.19,
https://arxiv.org/abs/1809.07200v2; Encyclopedia of Mathematics, Littlewood problem,
https://encyclopediaofmath.org/wiki/Littlewood_problem; McGehee, Pigno, Smith, Ann. of Math. 113
(1981) 613-618, https://doi.org/10.2307/2007000. Moved from
`OpenConjectures/Analysis/LittlewoodL1Conjecture`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.LittlewoodL1ConjectureWanted
