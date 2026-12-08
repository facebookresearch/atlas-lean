/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real

/-!
# Strong monotonicity of the p-Laplacian vector field

For `p ≥ 2` and vectors `ξ`, `η` in a real inner product space,
`⟪‖ξ‖ ^ (p - 2) • ξ - ‖η‖ ^ (p - 2) • η, ξ - η⟫ ≥ 2 ^ (1 - p) * ‖ξ - η‖ ^ p`, the strong monotonicity
of the map `ξ ↦ ‖ξ‖ ^ (p - 2) • ξ` underlying the `p`-Laplacian.

## Main results

* `InnerProductSpace.inner_norm_rpow_smul_sub_ge`
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace InnerProductSpace

/-- For `2 ≤ p`, `⟪‖ξ‖ ^ (p - 2) • ξ - ‖η‖ ^ (p - 2) • η, ξ - η⟫ ≥ (1 / 2 ^ (p - 1)) * ‖ξ - η‖ ^ p`. -/
theorem inner_norm_rpow_smul_sub_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (hp : 2 ≤ p) (ξ η : E) :
    ⟪(‖ξ‖ ^ (p - 2)) • ξ - (‖η‖ ^ (p - 2)) • η, ξ - η⟫ ≥
      (1 / (2 ^ (p - 1))) * ‖ξ - η‖ ^ p := by
  have hq : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hp0 : p ≠ 0 := by linarith
  have hdecomp :
      ⟪(‖ξ‖ ^ (p - 2)) • ξ - (‖η‖ ^ (p - 2)) • η, ξ - η⟫ =
        (1 / 2) * (‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) * ‖ξ - η‖ ^ 2 +
        (1 / 2) * (‖ξ‖ ^ (p - 2) - ‖η‖ ^ (p - 2)) *
          (‖ξ‖ ^ 2 - ‖η‖ ^ 2) := by
    rw [norm_sub_sq_real]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm η ξ]
    ring
  have hcorrection :
      0 ≤ (1 / 2) * (‖ξ‖ ^ (p - 2) - ‖η‖ ^ (p - 2)) *
        (‖ξ‖ ^ 2 - ‖η‖ ^ 2) := by
    have hsame :
        0 ≤ (‖ξ‖ ^ (p - 2) - ‖η‖ ^ (p - 2)) *
          (‖ξ‖ ^ 2 - ‖η‖ ^ 2) := by
      rcases le_total ‖ξ‖ ‖η‖ with hle | hle
      · apply mul_nonneg_of_nonpos_of_nonpos
        · exact sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg ξ) hle hq)
        · exact sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg ξ) (norm_nonneg η)).mpr hle)
      · apply mul_nonneg
        · exact sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg η) hle hq)
        · exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mpr hle)
    nlinarith
  have hmax0 : 0 ≤ max ‖ξ‖ ‖η‖ := (norm_nonneg ξ).trans (le_max_left _ _)
  have hdle : ‖ξ - η‖ ≤ 2 * max ‖ξ‖ ‖η‖ := by
    calc
      ‖ξ - η‖ ≤ ‖ξ‖ + ‖η‖ := norm_sub_le ξ η
      _ ≤ 2 * max ‖ξ‖ ‖η‖ := by
        have hx := le_max_left ‖ξ‖ ‖η‖
        have hy := le_max_right ‖ξ‖ ‖η‖
        linarith
  have hpowd :
      ‖ξ - η‖ ^ (p - 2) ≤
        (2 ^ (p - 2)) * (max ‖ξ‖ ‖η‖) ^ (p - 2) := by
    calc
      ‖ξ - η‖ ^ (p - 2) ≤ (2 * max ‖ξ‖ ‖η‖) ^ (p - 2) :=
        Real.rpow_le_rpow (norm_nonneg _) hdle hq
      _ = (2 ^ (p - 2)) * (max ‖ξ‖ ‖η‖) ^ (p - 2) := by
        rw [Real.mul_rpow (by norm_num) hmax0]
  have htwoq : (2 : ℝ) ^ (p - 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have hscaled :
      (1 / (2 ^ (p - 2))) * ‖ξ - η‖ ^ (p - 2) ≤
        (max ‖ξ‖ ‖η‖) ^ (p - 2) := by
    calc
      (1 / (2 ^ (p - 2))) * ‖ξ - η‖ ^ (p - 2) ≤
          (1 / (2 ^ (p - 2))) *
            ((2 ^ (p - 2)) * (max ‖ξ‖ ‖η‖) ^ (p - 2)) := by
              gcongr
      _ = (max ‖ξ‖ ‖η‖) ^ (p - 2) := by
        field_simp
  have hmaxpow :
      (max ‖ξ‖ ‖η‖) ^ (p - 2) ≤
        ‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2) := by
    rcases le_total ‖ξ‖ ‖η‖ with hle | hle
    · rw [max_eq_right hle]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg ξ) _)
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg η) _)
  have hradial :
      (1 / (2 ^ (p - 2))) * ‖ξ - η‖ ^ (p - 2) ≤
        ‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2) := hscaled.trans hmaxpow
  have hpow_split :
      ‖ξ - η‖ ^ p = ‖ξ - η‖ ^ (p - 2) * ‖ξ - η‖ ^ 2 := by
    calc
      ‖ξ - η‖ ^ p = ‖ξ - η‖ ^ ((p - 2) + 2) := by ring_nf
      _ = ‖ξ - η‖ ^ (p - 2) * ‖ξ - η‖ ^ (2 : ℝ) := by
        rw [Real.rpow_add' (norm_nonneg _) (by linarith)]
      _ = ‖ξ - η‖ ^ (p - 2) * ‖ξ - η‖ ^ 2 := by
        rw [Real.rpow_two]
  have htwo_split :
      (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 2) * 2 := by
    calc
      (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ ((p - 2) + 1) := by ring_nf
      _ = (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (1 : ℝ) := by
        exact Real.rpow_add (x := (2 : ℝ)) (by norm_num) (p - 2) 1
      _ = (2 : ℝ) ^ (p - 2) * 2 := by rw [Real.rpow_one]
  have hmain :
      (1 / (2 ^ (p - 1))) * ‖ξ - η‖ ^ p ≤
        (1 / 2) * (‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) * ‖ξ - η‖ ^ 2 := by
    calc
      (1 / (2 ^ (p - 1))) * ‖ξ - η‖ ^ p =
          (1 / 2) * ((1 / (2 ^ (p - 2))) * ‖ξ - η‖ ^ (p - 2)) *
            ‖ξ - η‖ ^ 2 := by
              rw [hpow_split, htwo_split]
              field_simp
      _ ≤ (1 / 2) * (‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) *
          ‖ξ - η‖ ^ 2 := by
            gcongr
  rw [hdecomp]
  exact hmain.trans (le_add_of_nonneg_right hcorrection)

end InnerProductSpace
