/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInverseComparisonOfMeasures

/-!
# Comparison of inverse Mellin transforms for comparable measures: API checks

A family compared with itself, and two Dirac masses `δ_2` compared with themselves, for `m = 2`,
`a = 0`, `σ = 1`.
-/

@[expose] public section

open Complex MeasureTheory Set MetaMathlibExt
open scoped ComplexOrder

/-- `t^{-1}` is integrable on `(0, ∞)` for a Dirac mass. -/
theorem MellinInverseComparisonOfMeasuresTest.integrableOn_dirac (c : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Ioi 0) (Measure.dirac c) :=
  ((integrable_const _).congr (ae_eq_dirac _).symm).integrableOn

/-- Any admissible family is comparable with itself. -/
example {r : ℕ} (μ : Fin r → Measure ℝ)
    (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Ioi 0) (μ j)) (x : ℝ) (hx : 0 < x) :
    mellinInv 1 (fun s => (∏ j, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) *
        ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x ≤
      mellinInv 1 (fun s => (∏ j, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) *
        ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x :=
  mellinInv_prod_transform_le_of_integrated_le le_rfl le_rfl one_pos μ μ hμ hμ
    (fun _ _ _ => le_rfl) hx

/-- Two Dirac masses at `2`. -/
example (x : ℝ) (hx : 0 < x) :
    mellinInv 1 (fun s =>
        (∏ _j : Fin 2, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂Measure.dirac (2 : ℝ)) *
          ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x ≤
      mellinInv 1 (fun s =>
        (∏ _j : Fin 2, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂Measure.dirac (2 : ℝ)) *
          ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x :=
  mellinInv_prod_transform_le_of_integrated_le (m := 2) (a := 0) (σ := 1) le_rfl le_rfl one_pos
    (fun _ => Measure.dirac (2 : ℝ)) (fun _ => Measure.dirac (2 : ℝ))
    (fun _ => MellinInverseComparisonOfMeasuresTest.integrableOn_dirac _)
    (fun _ => MellinInverseComparisonOfMeasuresTest.integrableOn_dirac _)
    (fun _ _ _ => le_rfl) hx

#check @mellinInv_prod_transform_le_of_integrated_le
