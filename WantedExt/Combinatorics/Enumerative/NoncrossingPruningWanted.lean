/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Batteries.Util.ProofWanted
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Combinatorics.Enumerative.NoncrossingPruning

/-!
# Asymptotic pruning order of saturated noncrossing partial matchings

Source: Emma Yu Jin and Markus E. Nebel, *The Expected Order of Saturated RNA Secondary
Structures*, ANALCO (2012), 84–91, doi:10.1137/1.9781611973020.11. The cubic is given in
§1; the mean and concentration estimates are the two main theorems of §2.
-/

namespace NoncrossingPruning

/-- For saturated noncrossing partial matchings, the positive-length counting series satisfies
its cubic identity. Under the uniform law at each size, the mean pruning order is `logb 4 n`
with relative error of order `logb 2 n / n`. For each positive `β`, the two-sided deviation
probability is bounded by a constant times `2 ^ (-x)`, uniformly for all sufficiently large
sizes and all real `x` between zero and `(1 / 2 - β) * logb 4 n`, inclusive. -/
theorem_wanted saturated_pruning_order :
    (let z := PowerSeries.X (R := ℤ);
      -(series ^ 3) * z ^ 4 - series ^ 2 * z ^ 2 * (z ^ 2 - 2) +
        series * (z ^ 2 - 1) + z * (1 + z) = 0) ∧
    ((fun n : ℕ => meanOrder n / Real.logb 4 n - 1) =O[Filter.atTop]
      (fun n : ℕ => Real.logb 2 n / n)) ∧
    (∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      0 ≤ x → x ≤ (1 / 2 - β) * Real.logb 4 n → deviation n x ≤ C * (2 : ℝ) ^ (-x))

end NoncrossingPruning
