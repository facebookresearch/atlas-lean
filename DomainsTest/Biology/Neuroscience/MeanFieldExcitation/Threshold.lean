/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.MeanFieldExcitation.Threshold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests of the deterministic mean-field threshold -/

namespace DomainsTest.Biology.Neuroscience.MeanFieldExcitation

open Domains.Biology.Neuroscience.MeanFieldExcitation Set Filter Function Real
open scoped Topology

private theorem half_fixed : IsFixedPt (step (gain 2 (1/2))) (1/2) := by
  change step _ _ = _
  rw [step_gain _ _ (by norm_num)]
  norm_num

private theorem half_gain : gain 2 (1/2) = 2 * log 2 := by
  rw [gain, show 1 - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, log_inv]
  ring

private theorem half_slope : deriv (step (gain 2 (1/2))) (1/2) = log 2 := by
  have hf := half_fixed.eq
  change 1 - exp _ = _ at hf
  rw [(hasDerivAt_step ..).deriv, show exp (-(gain 2 (1/2)) * (1/2)) = 1/2 by linarith, half_gain]
  ring

private theorem half_basin {q : ℝ} (hq : q ∈ Ioc 0 1) :
    Tendsto (fun n => (step (gain 2 (1/2)))^[n] q) atTop (𝓝 (1/2)) := by
  have hC : 0 < gain 2 (1/2) := gain_pos (by norm_num) (by constructor <;> norm_num)
  have hc : 1 < gain 2 (1/2) := by
    by_contra! h
    have := (silent_regime hC h).1 _ (by norm_num) half_fixed
    norm_num at this
  obtain ⟨r, _, _, hu, ht⟩ := active_regime hc
  simpa only [← hu _ (by norm_num) half_fixed] using ht q hq

private theorem half_threshold : criticalConnectivity (1 / 2) = 1 / log 2 := by
  rw [criticalConnectivity, show 1 - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, log_inv]
  ring

private theorem half_reciprocal_error : |1 / 2 - log 2| ≤ (log 2)^2 / 2 := by
  have h := (probability_at_threshold (p := 1 / 2) (by constructor <;> norm_num)).2
  rw [half_threshold] at h
  simpa [div_eq_mul_inv, mul_inv_rev, ← inv_pow] using h

private theorem zero_orbit (C : ℝ) (n : ℕ) : (step C)^[n] 0 = 0 :=
  (show IsFixedPt (step C) 0 from step_zero C).iterate n

private theorem critical_from_one : Tendsto (fun n => (step 1)^[n] 1) atTop (𝓝 0) ∧
    ¬ ∀ᶠ n : ℕ in atTop, (step 1)^[n] 1 ≤ (3/4 : ℝ) ^ n := by
  refine ⟨(silent_regime one_pos le_rfl).2 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  simpa using critical_not_geometric (q := 1) (ρ := 3/4) one_pos (by constructor <;> norm_num) 1

-- With K=0 or K=2 equiprobably and p=1/2, the true mean of the conditional responses is 3/8.
-- Replacing K by its mean (one) gives 1/2: the two operations are not interchangeable.
private theorem random_count_not_mean_count :
    let response := fun k : ℕ => 1 - (1 - (1/2 : ℚ)) ^ k
    (response 0 + response 2) / 2 = 3/8 ∧ response 1 = 1/2 ∧
      (response 0 + response 2) / 2 ≠ response 1 := by norm_num

end DomainsTest.Biology.Neuroscience.MeanFieldExcitation
