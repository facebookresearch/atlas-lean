/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.AWGNCapacityValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Filter Topology
open scoped NNReal
open MathlibExt.InformationTheory.AWGNCapacityValue

namespace MathlibExt.InformationTheory.EnergyPerBit

/-- **Low-power energy per bit of the scalar Gaussian channel.** With independent noise of
variance $N_0/2>0$, the input power divided by the single-use capacity in bits, normalized by
$N_0$, tends to $\ln 2$ as power decreases to zero.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §21.1, equation (21.3) in the proof of Theorem 21.2. -/
theorem normalized_low_power_limit (N : ℝ≥0) (hN : 0 < N) :
    Tendsto (fun P : ℝ => P / ((2 * (N : ℝ)) * (awgnCapacity P N).toReal))
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  have hn : (0 : ℝ) < N := hN
  have hd : HasDerivAt (fun P : ℝ => Real.log (1 + P / N)) (1 / N) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).div_const (N : ℝ)).const_add 1).log (by simp) using 1 <;> simp
  have hl : Tendsto (fun P : ℝ => Real.log (1 + P / N) / P) (𝓝[>] 0) (𝓝 (1 / N)) := by
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have ht := (hl.inv₀ (ne_of_gt (one_div_pos.mpr hn))).mul_const (Real.log 2 / N)
  apply Tendsto.congr' (f₁ := fun P : ℝ => (Real.log (1 + P / N) / P)⁻¹ * (Real.log 2 / N)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with P hP
    have hp : 0 < P := hP
    have hlog : 0 < Real.log (1 + P / (N : ℝ)) := Real.log_pos (by linarith [div_pos hp hn])
    rw [awgnCapacity_eq_ofReal_log hp.le hN, ENNReal.toReal_ofReal (div_nonneg hlog.le
      (mul_nonneg zero_le_two (Real.log_nonneg one_le_two)))]
    field_simp
  · convert ht using 1; field_simp

end MathlibExt.InformationTheory.EnergyPerBit
