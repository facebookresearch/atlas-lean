/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Elasticity.StrainInvariants

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for strain invariants

`MathlibExtTest.Physics.StrainInvariants.sheared_deformation` applies
`WantedExt.Biology.StrainInvariantsWanted.strain_invariants` to a sheared deformation with
determinant eight, a unit reference direction, and two distinct fibre-family directions.
It checks both tensor orders, all scalar invariants, determinant and tensor normalization,
and the trace contractions and scaling of both fibre families.

## Main results

- `MathlibExtTest.Physics.StrainInvariants.sheared_deformation` verifies the concrete invariant
  values and isochoric identities.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft
fibrous solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
pp. 561–563, the unit vector M after (3), equations (9), (10), (21), and the text
following (22),
https://doi.org/10.1016/j.euromechsol.2014.09.005.
-/

@[expose] public section

namespace MathlibExtTest.Physics.StrainInvariants

open Matrix

private theorem sheared_deformation :
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 1, 0; 0, 0, 4]
    let M : Fin 3 → ℝ := ![1, 0, 0]
    let a₀ : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1]]
    ∃ (C B Fbar Cbar : Matrix (Fin 3) (Fin 3) ℝ)
      (I₁ I₂ I₄ I₅ Ibar₁ : ℝ) (I₄family Ibar₄family : Fin 2 → ℝ),
      C = Fᵀ * F ∧ C = !![4, 2, 0; 2, 2, 0; 0, 0, 16] ∧
      B = F * Fᵀ ∧ B = !![5, 1, 0; 1, 1, 0; 0, 0, 16] ∧
      I₁ = trace C ∧ I₁ = 22 ∧
      I₂ = (I₁ ^ 2 - trace (C ^ 2)) / 2 ∧ I₂ = 100 ∧
      I₄ = dotProduct M (C.mulVec M) ∧ I₄ = 4 ∧
      I₅ = dotProduct M ((C ^ 2).mulVec M) ∧ I₅ = 20 ∧
      I₄family = ![4, 16] ∧
      Fbar = (1 / 2 : ℝ) • F ∧ Fbar.det = 1 ∧
      Cbar = Fbarᵀ * Fbar ∧ Cbar = (1 / 4 : ℝ) • C ∧
      Ibar₁ = trace Cbar ∧ Ibar₁ = 11 / 2 ∧
      Ibar₄family = ![1, 4] ∧
      (∀ i : Fin 2, Ibar₄family i = trace (Cbar * (vecMulVec (a₀ i) (a₀ i))ᵀ)) ∧
      (∀ i : Fin 2, Ibar₄family i = (1 / 4 : ℝ) * I₄family i) := by
  dsimp only
  let F : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 1, 0; 0, 0, 4]
  let M : Fin 3 → ℝ := ![1, 0, 0]
  let a₀ : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1]]
  have hdet : F.det = 8 := by norm_num [F, Matrix.det_fin_three]
  have hJ : 0 < F.det := by rw [hdet]; norm_num
  have hM : dotProduct M M = 1 := by norm_num [M, dotProduct, Fin.sum_univ_three]
  have hs : Real.rpow F.det (-(1 / 3 : ℝ)) = 1 / 2 := by
    rw [hdet]
    change (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg_one]
  have hq : Real.rpow F.det (-(2 / 3 : ℝ)) = 1 / 4 := by
    rw [hdet]
    change (8 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / 4
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg, Real.rpow_two]
  obtain ⟨C, B, Fbar, Cbar, I₁, I₂, I₄, I₅, Ibar₁, I₄family, Ibar₄family,
    hC, hB, hI₁, hI₂, hI₄, hI₅, hfamily, hFbar, hFdet, hCbar, hscale,
    hIbar, hIbarScale, hbarFamily, hfamilyScale⟩ :=
    WantedExt.Biology.StrainInvariantsWanted.strain_invariants F M a₀ hJ hM
  have hCvalue : C = !![4, 2, 0; 2, 2, 0; 0, 0, 16] := by
    rw [hC]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.mul_apply, Fin.sum_univ_three]
  have hBvalue : B = !![5, 1, 0; 1, 1, 0; 0, 0, 16] := by
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.mul_apply, Fin.sum_univ_three]
  have hI₁value : I₁ = 22 := by
    norm_num [hI₁, hCvalue, Matrix.trace, Fin.sum_univ_three]
  have hI₂value : I₂ = 100 := by
    norm_num [hI₂, hI₁value, hCvalue, pow_two, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hI₄value : I₄ = 4 := by
    norm_num [hI₄, hCvalue, M, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hI₅value : I₅ = 20 := by
    norm_num [hI₅, hCvalue, M, pow_two, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hfamilyValue : I₄family = ![4, 16] := by
    ext i
    rw [hfamily i]
    fin_cases i <;>
      norm_num [hCvalue, a₀, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec,
        Matrix.transpose_apply, Matrix.vecHead, Matrix.vecTail, Function.swap_def,
        Fin.sum_univ_three]
  have hbarFamilyValue : Ibar₄family = ![1, 4] := by
    ext i
    rw [hfamilyScale i, hq, hfamilyValue]
    fin_cases i <;> norm_num
  refine ⟨C, B, Fbar, Cbar, I₁, I₂, I₄, I₅, Ibar₁, I₄family, Ibar₄family,
    hC, hCvalue, hB, hBvalue, hI₁, hI₁value, hI₂, hI₂value, hI₄, hI₄value,
    hI₅, hI₅value, hfamilyValue, ?_, hFdet, hCbar, ?_, hIbar, ?_,
    hbarFamilyValue, hbarFamily, ?_⟩
  · simpa only [hs] using hFbar
  · simpa only [hq] using hscale
  · rw [hIbarScale, hq, hI₁value]
    norm_num
  · simpa only [hq] using hfamilyScale

end MathlibExtTest.Physics.StrainInvariants
