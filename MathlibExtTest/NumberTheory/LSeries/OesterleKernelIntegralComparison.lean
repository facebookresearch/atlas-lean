/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleKernelIntegralComparison

/-!
# Comparing the integrals of `J(U*)` for comparable measures: API checks
-/

@[expose] public section

open MetaMathlibExt Complex MeasureTheory Set
open scoped ComplexOrder

/-- With the same measure `δ_1` on both sides (`r = 1`, `m = 3`). -/
example {d M σ : ℝ} (hd : 0 < d) (hM : 0 < M) (hσ : 1 / 2 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j : Fin 1, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I))
            ∂(fun _ => Measure.dirac (1 : ℝ)) j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ ≤
      (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j : Fin 1, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I))
            ∂(fun _ => Measure.dirac (1 : ℝ)) j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ :=
  kernelIntegral_le_of_integrated_le hd hM (by norm_num) hσ (fun _ => Measure.dirac 1)
    (fun _ => Measure.dirac 1) (fun _ => (integrable_dirac eNorm_lt_top).integrableOn)
    (fun _ => (integrable_dirac eNorm_lt_top).integrableOn) (fun _ _ _ => le_rfl) |>.2.2

#check @kernelIntegral_le_of_integrated_le

#check @MetaMathlibExt.kernelIntegral_le_of_integrated_le_of_fundamental
