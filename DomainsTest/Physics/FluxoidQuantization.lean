/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.FluxoidQuantization
import all MathlibExt.Physics.ProbabilityCurrentContinuity

/-! Tests for the phase at the argument cut and the orientation of magnetic flux. -/

open Set Matrix MeasureTheory WantedExt.Physics FluxoidQuantization

namespace DomainsTest.Physics.FluxoidQuantization

-- A constant negative wave function is on the principal argument cut, but its phase loop
-- still has winding zero, even for a nonconstant path and a negative charge.
example {x : Fin 2 → ℝ} (γ : Path x x) (hγ : γ.IsPiecewiseC1) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ η : Path ((-1 : ℂ).arg : AddCircle (2 * Real.pi)) ((-1 : ℂ).arg : AddCircle (2 * Real.pi)),
      (∀ s, η s = ((-1 : ℂ).arg : AddCircle (2 * Real.pi))) ∧
      AddCircle.windingNumber (.of (.mk η)) = 0 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨η, hη, hi, _⟩ := fluxoid_quantization 2 le_rfl univ isOpen_univ 1 1 (-1)
    zero_lt_one zero_lt_one (by norm_num) (fun _ => -1) contDiffOn_const (by simp)
    (fun _ => 0) continuousOn_const x γ (fun _ => mem_univ _) hγ (by
      intro s; ext j
      simp [ProbabilityCurrentContinuity.current, ProbabilityCurrentContinuity.spatialPartial,
        lineDeriv])
  refine ⟨η, hη, ?_⟩
  simpa [Real.pi_ne_zero] using hi.symm

-- A unit curl in the third direction has flux -1 through a unit square parametrized by (v,u,0).
example :
    let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi ![0, ContinuousLinearMap.proj 0, 0]
    let r : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ, 0]
    surfaceFlux A 1 (fun _ => r) = -1 := by
  intro A r
  have hu : UniqueDiffOn ℝ square :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  simp only [surfaceFlux, Fin.sum_univ_one]
  calc
    _ = ∫ _p in square, (-1 : ℝ) := by
      refine setIntegral_congr_fun (s := square) (isClosed_Icc.prod isClosed_Icc).measurableSet ?_
      intro p hp
      dsimp only
      rw [r.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu p hp)]
      simp only [curl, A.hasFDerivAt.fderiv]
      simp [A, r, cross_apply, dotProduct, Fin.sum_univ_three]
    _ = _ := by
      simp [square, -Icc_prod_Icc, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc]

end DomainsTest.Physics.FluxoidQuantization
