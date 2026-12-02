/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Cheminformatics.DescriptorDivergenceScore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Examples of the descriptor-divergence score

The benchmark examples have `k ≥ 1`: zero, infinite, and mixed divergences, a finite
logarithmic divergence, a strict comparison, and the limit with the other descriptors fixed.
A separate empty-vector example checks the totalized value at `k = 0`, outside the benchmark.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.DescriptorDivergenceScore

open scoped ENNReal Topology

/-- For `k = 3`, three zero divergences give the maximum score. -/
theorem allZero_example : descriptorDivergenceScore (fun _ : Fin 3 ↦ 0) = 1 := by
  norm_num [descriptorDivergenceScore, expNegDivergence]

/-- For `k = 3`, three infinite divergences give the minimum score. -/
theorem allTop_example : descriptorDivergenceScore (fun _ : Fin 3 ↦ ⊤) = 0 := by
  simp [descriptorDivergenceScore, expNegDivergence]

/-- For `k = 2`, a zero and an infinite divergence average to one half, not one. -/
theorem zero_top_example :
    descriptorDivergenceScore (fun i : Fin 2 ↦ if i = 0 then 0 else ⊤) = 1 / 2 := by
  norm_num [descriptorDivergenceScore, Fin.sum_univ_two, expNegDivergence]

/-- For `k = 1`, the finite divergence `log 2` has score one half. -/
theorem log_two_example :
    descriptorDivergenceScore (fun _ : Fin 1 ↦ ENNReal.ofReal (Real.log 2)) = 1 / 2 := by
  have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  simp [descriptorDivergenceScore, expNegDivergence, ENNReal.toReal_ofReal h, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

/-- For `k = 2`, increasing zero to one strictly lowers the score even when the other
coordinate stays infinite. -/
theorem strict_decrease_example :
    descriptorDivergenceScore (fun i : Fin 2 ↦ if i = 0 then 1 else ⊤) <
      descriptorDivergenceScore (fun i : Fin 2 ↦ if i = 0 then 0 else ⊤) := by
  apply descriptorDivergenceScore_lt_of_lt (by decide)
  · intro i
    by_cases h : i = 0 <;> simp [h]
  · exact ⟨0, by simp⟩

/-- For `k = 1` there is no other descriptor, so the saturation limit is zero. -/
theorem singleton_limit_example :
    Filter.Tendsto (fun d ↦ descriptorDivergenceScore
      (Function.update (fun _ : Fin 1 ↦ 0) 0 d)) (𝓝 ⊤) (𝓝 0) := by
  simpa using tendsto_descriptorDivergenceScore_update_top (fun _ : Fin 1 ↦ 0) 0

/-- For `k = 2` and a fixed zero divergence, the limit as the other diverges is one half. -/
theorem half_limit_example :
    Filter.Tendsto (fun d ↦ descriptorDivergenceScore
      (Function.update (fun _ : Fin 2 ↦ 0) 1 d)) (𝓝 ⊤) (𝓝 (1 / 2)) := by
  simpa [expNegDivergence] using tendsto_descriptorDivergenceScore_update_top (fun _ : Fin 2 ↦ 0) 1

/-- For `k = 2` with the other divergence already infinite, the saturation limit is zero. -/
theorem both_infinite_limit_example :
    Filter.Tendsto (fun d ↦ descriptorDivergenceScore
      (Function.update (fun _ : Fin 2 ↦ ⊤) 1 d)) (𝓝 ⊤) (𝓝 0) := by
  simpa [expNegDivergence] using tendsto_descriptorDivergenceScore_update_top (fun _ : Fin 2 ↦ ⊤) 1

/-- For `k = 0`, solely the totalized definition applies: its value is zero, not one. -/
theorem empty_example (D : Fin 0 → ℝ≥0∞) : descriptorDivergenceScore D = 0 := by
  simp [descriptorDivergenceScore]

end Domains.Chemistry.Cheminformatics.DescriptorDivergenceScore
