/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesStability
import Mathlib.MeasureTheory.Integral.Prod

/-! # Checks for the spatial graph norm and dual time tests -/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped ENNReal BigOperators

variable {n : ℕ} {Ω : Set (E n)} {T : ℝ}

-- A nonzero constant satisfies the Neumann condition. Its norm does not require zero trace.
example (hΩ : volume Ω < ⊤) :
    spatialTrajectoryNorm Ω T .neumannH2 (fun _ _ => 1) =
      cylinderL2Norm Ω T (fun _ _ => 1) :=
  spatialTrajectoryNorm_neumannH2_const hΩ T 1

private def constantNeumannTest (hΩ : volume Ω < ⊤) (θ : ℝ → ℝ) (hθ : IsTimeTest T θ) :
    SobolevTensorTest Ω T .neumannH2 where
  size := 1
  time := fun _ => θ
  space := fun _ _ => 1
  grad := fun _ _ _ => 0
  lap := fun _ _ => 0
  time_test := fun _ => hθ
  space_test := fun _ => memNeumannH2_const hΩ 1

-- With a genuine Neumann spatial test, the derivative distribution of a nonzero constant
-- is zero because the temporal test derivative integrates to zero, not because the test
-- is forced to have zero spatial trace.
example (hΩ : volume Ω < ⊤) (hT : 0 < T) (θ : ℝ → ℝ) (hθ : IsTimeTest T θ) :
    (constantNeumannTest hΩ θ hθ).pairing true (fun _ _ => 1) = 0 := by
  have heval (t : ℝ) (x : E n) :
      (constantNeumannTest hΩ θ hθ).eval true t x = deriv θ t := by
    change (∑ _j : Fin 1, deriv θ t * 1) = deriv θ t
    simp
  simp only [SobolevTensorTest.pairing, heval, one_mul]
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (E n))) (deriv θ) (fun _ => (1 : ℝ)) (Ioo 0 T) Ω
  simp only [mul_one] at h
  rw [← Measure.volume_eq_prod] at h
  rw [h, integral_deriv_timeTest hT hθ, zero_mul, abs_zero, ENNReal.ofReal_zero]

-- Same L² trajectory, potentially distinct everywhere representatives on null sets.
example {u v : ℝ → E n → ℝ}
    (huv : Function.uncurry u =ᵐ[volume.restrict (Ioo 0 T ×ˢ Ω)] Function.uncurry v) :
    dualTimeH1Norm Ω T .h1 u = dualTimeH1Norm Ω T .h1 v := by
  simp only [dualTimeH1Norm, timeDualComponent_congr_ae _ huv]

example {u : ℝ → E n → ℝ} (hu : ¬ MemL2Q Ω T u) :
    dualTimeH1Norm Ω T .neumannH2 u = ⊤ := by
  simp [dualTimeH1Norm, timeDualComponent_eq_top _ hu]

example : dualTimeH1Norm Ω T .h1 0 = 0 := by
  simp [dualTimeH1Norm]

-- A nonzero constant on a cylinder of infinite volume is not in ambient L². Neither
-- a dual component nor the Neumann trajectory norm then reports a finite estimate.
example (hΩ : volume Ω = ⊤) (hT : 0 < T) :
    timeDualComponent Ω T .h1 true (fun _ _ => 1) = ⊤ ∧
      spatialTrajectoryNorm Ω T .neumannH2 (fun _ _ => 1) = ⊤ := by
  have hvol : (volume.restrict (Ioo 0 T ×ˢ Ω)) univ = ⊤ := by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, hΩ]
    rw [ENNReal.mul_top (by simpa [Real.volume_Ioo] using hT)]
  have hmem : ¬ MemL2Q Ω T (fun _ _ => 1) := by
    intro h
    change MemLp (fun _ : ℝ × E n => (1 : ℝ)) 2 _ at h
    simpa [hvol] using (memLp_const_iff (by norm_num) (by simp)).mp h
  exact ⟨timeDualComponent_eq_top true hmem,
    spatialTrajectoryNorm_neumannH2_eq_top (fun ⟨_, _, hw⟩ => hmem hw.1)⟩

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
