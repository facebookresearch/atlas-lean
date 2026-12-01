/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInverseProductOfTransforms

/-!
# Inverse Mellin transforms of products of transforms of positive measures: API checks

Instances with one Dirac mass `δ_2` (so `μ̂(s) = 2^{-s}`) and with no measure at all (`r = 0`,
where `J` is the inverse Mellin transform of `(s - a)^{-m}` itself).
-/

@[expose] public section

open Complex MeasureTheory Set MetaMathlibExt
open scoped ComplexOrder

/-- `t^{-1}` is integrable on `(0, ∞)` for the Dirac mass at `2`. -/
theorem MellinInverseProductOfTransformsTest.integrableOn_dirac_two :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Ioi 0) (Measure.dirac (2 : ℝ)) :=
  ((integrable_const _).congr (ae_eq_dirac _).symm).integrableOn

/-- With one Dirac mass at `2`, `m = 2`, `a = 0` and `σ = 1`, `J(x)` is real and nonnegative. -/
example (x : ℝ) (hx : 0 < x) :
    0 ≤ mellinInv 1 (fun s =>
      (∏ _j : Fin 1, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂Measure.dirac (2 : ℝ)) *
        ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x :=
  (mellinInv_prod_transform_inv_sub_pow (r := 1) (m := 2) le_rfl one_pos
    (fun _ => Measure.dirac (2 : ℝ))
    (fun _ => MellinInverseProductOfTransformsTest.integrableOn_dirac_two)).2.2.1 x hx

/-- For `a = 0`, the real part of `J` is decreasing and convex on `(0, ∞)`. -/
example :
    AntitoneOn (fun x : ℝ => (mellinInv 1 (fun s =>
        (∏ _j : Fin 1, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂Measure.dirac (2 : ℝ)) *
          ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x).re) (Ioi 0) ∧
      ConvexOn ℝ (Ioi 0) (fun x : ℝ => (mellinInv 1 (fun s =>
        (∏ _j : Fin 1, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂Measure.dirac (2 : ℝ)) *
          ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x).re) :=
  (mellinInv_prod_transform_inv_sub_pow (r := 1) (m := 2) le_rfl one_pos
    (fun _ => Measure.dirac (2 : ℝ))
    (fun _ => MellinInverseProductOfTransformsTest.integrableOn_dirac_two)).2.2.2 le_rfl

/-- With no measures, `J` is `I`, and the formula integrates over the one-point space
`Fin 0 → ℝ`. -/
example (x : ℝ) (hx : 0 < x) :
    mellinInv 1 (fun s =>
      (∏ j : Fin 0, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂(Fin.elim0 j : Measure ℝ)) *
        ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x =
      ∫ t, mellinInv 1 (fun s => ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) (x * ∏ j, t j)
        ∂Measure.pi (fun j => (Fin.elim0 j : Measure ℝ).restrict (Ioi 0)) :=
  (mellinInv_prod_transform_inv_sub_pow (r := 0) (m := 2) le_rfl one_pos Fin.elim0
    (fun j => Fin.elim0 j)).2.1 x hx |>.2

#check @mellinInv_prod_transform_inv_sub_pow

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
    (fun _ => MellinInverseProductOfTransformsTest.integrableOn_dirac_two) hx).2.2

#check @mellinInv_prod_transform_mul
