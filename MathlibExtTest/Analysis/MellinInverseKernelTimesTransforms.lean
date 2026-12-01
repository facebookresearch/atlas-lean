/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInverseKernelTimesTransforms

/-! Tests for `MathlibExt.Analysis.MellinInverseKernelTimesTransforms`. -/

@[expose] public section

open Complex MeasureTheory Set MetaMathlibExt
open scoped ComplexOrder

/-- `t^{-1}` is integrable on `(0, ∞)` for the Dirac mass at `2`. -/
theorem MellinInverseKernelTimesTransformsTest.integrableOn_dirac_two :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Ioi 0) (Measure.dirac (2 : ℝ)) :=
  ((integrable_const _).congr (ae_eq_dirac _).symm).integrableOn

/-- The general-kernel formula for `G(s) = (s - 1/2)^{-3}` and the Dirac mass at `2`. -/
example {x : ℝ} (hx : 0 < x) :
    mellinInv 1 (fun s => (∏ _j : Fin 1, ∫ t in Ioi 0, (t : ℂ) ^ (-s)
        ∂Measure.dirac (2 : ℝ)) * ((s - 1 / 2) ^ 3)⁻¹) x =
      ∫ t, mellinInv 1 (fun s => ((s - 1 / 2) ^ 3)⁻¹) (x * ∏ j, t j)
        ∂Measure.pi (fun _ : Fin 1 => (Measure.dirac (2 : ℝ)).restrict (Ioi 0)) :=
  (mellinInv_prod_transform_mul (fun s => ((s - 1 / 2) ^ 3)⁻¹)
    (by simpa using (MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical
      (m := 3) (a := 1 / 2) (σ := 1) (by norm_num) (by norm_num)))
    (fun _ => Measure.dirac 2)
    (fun _ => MellinInverseKernelTimesTransformsTest.integrableOn_dirac_two) hx).2.2

#check @mellinInv_prod_transform_mul
