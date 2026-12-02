/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Adsorption.SurfaceExcessAdsorption
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Examples of surface excess and absolute adsorption

All numerical states have `0 ≤ c_g` and `0 ≤ V_a ≤ V_g`. They check the positive low-density
excess, the exact correction, the invariance of absolute uptake on shifting both volumes,
and zero and negative excess with positive absolute uptake. The affine identities themselves
hold over all reals. The final example takes `V_a = V_g = 1`, density `1 - exp (-p)` and
absolute uptake twice that density. For physical pressures `0 ≤ p` the density is nonnegative;
the absolute uptake tends to `2`, yet the excess is strictly increasing even on the whole line.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.SurfaceExcessAdsorption

open Filter Topology

-- A dilute reference accounts for 2/5 of the 3 units introduced.
private theorem dilute_example : homogeneousGasAmount (1 / 10) 4 = 2 / 5 ∧
    surfaceExcessAmount 3 (1 / 10) 4 = 13 / 5 ∧ 0 < surfaceExcessAmount 3 (1 / 10) 4 := by
  norm_num [surfaceExcessAmount, homogeneousGasAmount]

-- The gap is exactly 3/2, not just bounded by the amount of introduced gas.
private theorem gap_example : absoluteAdsorbedAmount (surfaceExcessAmount 10 (1 / 2) 4) (1 / 2) 3 -
    surfaceExcessAmount 10 (1 / 2) 4 = 3 / 2 := by
  rw [absoluteAdsorbedAmount_sub_excess]
  norm_num

-- Moving both volumes by one lowers the excess by two but leaves the absolute uptake unchanged.
private theorem shift_example : surfaceExcessAmount 12 2 5 - surfaceExcessAmount 12 2 4 = -2 ∧
    absoluteAdsorbedAmount (surfaceExcessAmount 12 2 5) 2 3 =
      absoluteAdsorbedAmount (surfaceExcessAmount 12 2 4) 2 2 := by
  constructor
  · simpa only [show (4 : ℝ) + 1 = 5 by norm_num, mul_one] using
      surfaceExcessAmount_shift_sub 12 2 4 1
  · apply absoluteAdsorbedAmount_eq_of_exterior_eq
    norm_num

-- At the threshold M / V_a = 3/2 the excess can be zero, not strictly negative.
private theorem threshold_example : absoluteAdsorbedAmount (surfaceExcessAmount 6 (3 / 2) 4)
    (3 / 2) 2 = 3 ∧ surfaceExcessAmount 6 (3 / 2) 4 = 0 := by
  norm_num [absoluteAdsorbedAmount, surfaceExcessAmount, homogeneousGasAmount]

-- Above that threshold, absolute uptake is still 3 even though the excess is negative.
private theorem negative_example : absoluteAdsorbedAmount (surfaceExcessAmount 11 4 4) 4 2 = 3 ∧
    surfaceExcessAmount 11 4 4 < 0 := by
  have h : absoluteAdsorbedAmount (surfaceExcessAmount 11 4 4) 4 2 = 3 := by
    norm_num [absoluteAdsorbedAmount, surfaceExcessAmount, homogeneousGasAmount]
  exact ⟨h, excess_neg_of_density_gt _ 4 2 3 h.le (by norm_num) (by norm_num)⟩

-- A plateau in the limit is not a constant plateau: the excess need never turn down.
private theorem saturating_example : let c := fun p : ℝ => 1 - Real.exp (-p)
    let σ := fun p => surfaceExcessAmount (2 * c p) (c p) 1
    (∀ p, 0 ≤ p → 0 ≤ c p) ∧ (∀ p, σ p = c p) ∧
      Tendsto (fun p => absoluteAdsorbedAmount (σ p) (c p) 1) atTop (𝓝 2) ∧ StrictMono σ := by
  dsimp only
  have hs (p : ℝ) : surfaceExcessAmount (2 * (1 - Real.exp (-p))) (1 - Real.exp (-p)) 1 =
      1 - Real.exp (-p) := by simp [surfaceExcessAmount, homogeneousGasAmount, two_mul]
  refine ⟨fun p hp => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)), hs, ?_, ?_⟩
  · simpa only [absoluteAdsorbedAmount_eq_sub, sub_self, mul_zero, sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 2
  · intro p q hpq
    simpa only [hs] using sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hpq)) 1

end Domains.Chemistry.Adsorption.SurfaceExcessAdsorption
