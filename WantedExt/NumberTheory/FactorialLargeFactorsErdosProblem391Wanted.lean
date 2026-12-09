/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Factoring n! into n large factors (Erdős Problem 391)

Erdős Problem 391: let `t(n)` be maximal such that `n! = a₁ ⋯ aₙ` with `t(n) = a₁ ≤ ⋯ ≤ aₙ`. Is `lim
t(n)/n = 1/e`? Is there `c > 0` with `t(n)/n ≤ 1/e - c/log n` for infinitely many `n`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391LargestLeastFactorDeficitHolds

@[expose] public section

namespace MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #391, https://www.erdosproblems.com/391 (status PROVED
(LEAN)). UnsolvedMath record UM-30006849 (`EP-391`), dataset ulamai/UnsolvedMath v1.8.0.

This module states the first question of Erdős Problem 391, `t(n)/n → 1/e`
(`largestLeastFactorRatioTendsto`), as the wanted `largestLeastFactorRatioTendsto_holds`; it is the
only target left here. `t(n)` (`largestLeastFactor`), the second question
(`largestLeastFactorDeficit`) and its proof `largestLeastFactorDeficit_holds` are in
`MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391LargestLeastFactorDeficitHolds`, which
this module re-exports. The request to "obtain good bounds" is not stated. Compared with the
formal-conjectures statement `ErdosProblems/391.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 391, first question: `t(n) / n → 1 / e`. -/
def largestLeastFactorRatioTendsto : Prop :=
  Filter.Tendsto (fun n : ℕ => (largestLeastFactor n : ℝ) / n) Filter.atTop
    (nhds (1 / Real.exp 1))

/--
Resolved true: Alexeev, Conway, Rosenfeld, Sutherland, Tao, Uhr and Ventullo proved `t(n)/n → 1/e`,
as a consequence of the sharper asymptotic `t(n)/n = 1/e - c₀/log n + O((log n)^{-1-c})` with
`c₀ = 0.3044…`, which is not proved here; erdosproblems.com/391 lists the problem as proved. Source:
T. F. Bloom, Erdős Problems, Problem #391,
https://www.erdosproblems.com/391 (status PROVED (LEAN)); resolution: B. Alexeev, E. Conway, M.
Rosenfeld, A. Sutherland, T. Tao, M. Uhr and K. Ventullo, Decomposing a factorial into large
factors, arXiv:2503.20170 (2025), t(n)/n = 1/e - c₀/log n + O((log n)^{-1-c}) with c₀ = 0.3044…
(erdosproblems.com/391), https://arxiv.org/abs/2503.20170.
-/
public theorem_wanted largestLeastFactorRatioTendsto_holds : largestLeastFactorRatioTendsto

end MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391Wanted
