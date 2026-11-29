/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInverseProductReduction

/-!
# Reduction of the product formula to one measure: API checks

Two Dirac masses at `2`, split at the index `0`.
-/

@[expose] public section

open Complex MeasureTheory Set MetaMathlibExt

/-- `t^{-1}` is integrable on `(0, ∞)` for a Dirac mass. -/
theorem MellinInverseProductReductionTest.integrableOn_dirac (c : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Ioi 0) (Measure.dirac c) :=
  ((integrable_const _).congr (ae_eq_dirac _).symm).integrableOn

/-- For two Dirac masses at `2`, `m = 2`, `a = 0`, `σ = 1`, splitting at the index `0` writes
`J(x)` as an integral over the remaining measure. -/
example (x : ℝ) (hx : 0 < x) :
    mellinInv 1 (fun s => (∏ _i : Fin 2, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂Measure.dirac (2 : ℝ)) *
        ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x =
      ∫ u : Fin 1 → ℝ, (∫ t in Ioi 0,
          mellinInv 1 (fun s => ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) ((x * ∏ i, u i) * t)
          ∂Measure.dirac (2 : ℝ))
        ∂Measure.pi (fun _ => (Measure.dirac (2 : ℝ)).restrict (Ioi 0)) :=
  mellinInv_prod_transform_eq_integral_one_measure (n := 1) (m := 2) (a := 0) (σ := 1) le_rfl
    one_pos (fun _ => Measure.dirac (2 : ℝ))
    (fun _ => MellinInverseProductReductionTest.integrableOn_dirac _) 0 hx

#check @mellinInv_prod_transform_eq_integral_one_measure
