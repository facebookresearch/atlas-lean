/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.AdaptiveKalmanLearningRate

/-!
# Tests of the averaged adaptive Kalman learning-rate trade-off

The tests use two alternating nonzero regressors with information eigenvalues `1` and `4`.
The covariance budget `1 / 3` and one-step contraction budget `1 / 2` select the unique
learning rate `1 / 2`, and the expected error contracts geometrically from a nonzero initial error.
-/

namespace DomainsTest.Biology.Neuroscience.AdaptiveKalmanLearningRate

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.AdaptiveKalmanLearningRateWanted

private def regressor (t : ℕ) : Fin 2 → ℝ :=
  if t % 2 = 0 then ![2, 0] else ![0, 4]

private theorem regressor_periodic : Function.Periodic regressor 2 := by
  intro t
  simp [regressor]

private theorem information_pos (i : Fin 2) : 0 < (![1, 4] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num

private theorem information_order : Monotone (![1, 4] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at *

private theorem information_average :
    (2 : ℝ)⁻¹ • (∑ t ∈ Finset.range 2,
      ((2 : ℝ)⁻¹ • vecMulVec (regressor (t + 1)) (regressor (t + 1)))) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![1, 4] * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [regressor, Finset.sum_range_succ, Matrix.vecMulVec, Matrix.diagonal]

private theorem meanFactor_half : meanFactor 1 (1 / 2) = (1 / 2 : ℝ) := by
  have hs9 : Real.sqrt 9 = 3 := by norm_num [Real.sqrt_eq_iff_eq_sq]
  have hs4 : Real.sqrt 4 = 2 := by norm_num [Real.sqrt_eq_iff_eq_sq]
  norm_num [meanFactor, kappa, Real.sqrt_div, hs9, hs4]

example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hz : ∀ t, Measurable (z t))
    (hind : iIndepFun z P) (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1)
    (s : ℝ) (hs : 0 < s) :
    (‖toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (steadyErrorCovariance 1 ![1, 4] s)‖ ≤ 1 / 3 ∧
      meanFactor 1 s ≤ 1 / 2) ↔ s = 1 / 2 := by
  have ht := adaptiveKalman_learningRate_tradeoff 2 2 (by norm_num) 2 (by norm_num)
    regressor regressor_periodic 1 (by simp) ![1, 4] information_pos information_order
    information_average Ω P z hz hind hlaw (WithLp.toLp 2 ![1, 2]) 0 s hs
  have hV := ht.2.2.2.2.2.2.2.2.2.1 (1 / 3) (by norm_num) (by norm_num)
  have hE := ht.2.2.2.2.2.2.2.2.2.2 (1 / 2) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv := hV.2 s hs
  have he := hE.2.2 s hs
  norm_num at hv he
  rw [hv, he]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => by simp [h]⟩

example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hz : ∀ t, Measurable (z t))
    (hind : iIndepFun z P) (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1)
    (t : ℕ) :
    ‖∫ ω, encodingError 1 ![1, 4] (1 / 2) (WithLp.toLp 2 ![1, 2]) 0
        (fun k => z k ω) t ∂P‖ ≤ (1 / 2 : ℝ) ^ t * Real.sqrt 5 := by
  have ht := adaptiveKalman_learningRate_tradeoff 2 2 (by norm_num) 2 (by norm_num)
    regressor regressor_periodic 1 (by simp) ![1, 4] information_pos information_order
    information_average Ω P z hz hind hlaw (WithLp.toLp 2 ![1, 2]) 0 (1 / 2) (by norm_num)
  have hb := ht.2.2.2.2.2.2.2.2.1 t
  have hn : ‖(WithLp.toLp 2 ![1, 2] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two]
  simpa only [Matrix.cons_val_zero, sub_zero, meanFactor_half, hn] using hb


example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hz : ∀ t, Measurable (z t))
    (hind : iIndepFun z P) (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1) :
    Tendsto (fun t => (fun i j => covariance
      (fun ω => encodingError 1 ![1, 4] (1 / 2) (WithLp.toLp 2 ![1, 2]) 0
        (fun k => z k ω) t i)
      (fun ω => encodingError 1 ![1, 4] (1 / 2) (WithLp.toLp 2 ![1, 2]) 0
        (fun k => z k ω) t j) P : Matrix (Fin 2) (Fin 2) ℝ)) atTop
      (𝓝 (diagonal ![1 / 3, 1 / Real.sqrt 48])) := by
  have ht := adaptiveKalman_learningRate_tradeoff 2 2 (by norm_num) 2 (by norm_num)
    regressor regressor_periodic 1 (by simp) ![1, 4] information_pos information_order
    information_average Ω P z hz hind hlaw (WithLp.toLp 2 ![1, 2]) 0 (1 / 2) (by norm_num)
  have hc : steadyErrorCovariance (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 4] (1 / 2) =
      diagonal ![1 / 3, 1 / Real.sqrt 48] := by
    simp only [steadyErrorCovariance, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    apply congrArg diagonal
    funext i
    have hs9 : Real.sqrt 9 = 3 := by norm_num [Real.sqrt_eq_iff_eq_sq]
    fin_cases i <;> norm_num [errorVariance, hs9]
  have hlim := ht.1
  rw [hc] at hlim
  exact hlim

example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hz : ∀ t, Measurable (z t))
    (hind : iIndepFun z P) (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1) :
    errorVariance 1 (1 / 4) < errorVariance 1 (1 / 2) ∧
      meanFactor 1 1 < 1 / 2 ∧ meanFactor 4 (1 / 2) ≤ 1 / 2 ∧
      meanFactor 4 (1 / 2) = 1 - (Real.sqrt 12 - 2) / 2 ∧
      (∀ i : Fin 2, 0 < meanFactor (![1, 4] i) (1 / 2) ∧
        meanFactor (![1, 4] i) (1 / 2) < 1) ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (diagonal ![1 / 2, meanFactor 4 (1 / 2)])‖ = 1 / 2 ∧
      (∀ t, (∫ ω, encodingError 1 ![1, 4] (1 / 2) (WithLp.toLp 2 ![1, 2]) 0
          (fun k => z k ω) (t + 1) ∂P) =
        toEuclideanLin (diagonal ![1 / 2, meanFactor 4 (1 / 2)])
          (∫ ω, encodingError 1 ![1, 4] (1 / 2) (WithLp.toLp 2 ![1, 2]) 0
            (fun k => z k ω) t ∂P)) := by
  have ht := adaptiveKalman_learningRate_tradeoff 2 2 (by norm_num) 2 (by norm_num)
    regressor regressor_periodic 1 (by simp) ![1, 4] information_pos information_order
    information_average Ω P z hz hind hlaw (WithLp.toLp 2 ![1, 2]) 0 (1 / 2) (by norm_num)
  have hmono := ht.2.1 0 (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hanti := ht.2.2.2.2.2.1 0 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1 / 2 : ℝ) < 1)
  have horder := ht.2.2.2.2.2.2.1 1
  have hformula := ht.2.2.2.1 1
  have hnorm := ht.2.2.2.2.2.2.2.1
  have hrec := ht.2.2.1
  have hdiag : (diagonal (fun i : Fin 2 => meanFactor (![1, 4] i) (1 / 2))) =
      diagonal ![1 / 2, meanFactor 4 (1 / 2)] := by
    apply congrArg diagonal
    funext i
    fin_cases i
    · exact meanFactor_half
    · rfl
  norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_pow, mul_one, one_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    meanFactor_half] at hmono hanti horder hformula hnorm hrec
  rw [hdiag] at hnorm hrec
  refine ⟨hmono, hanti, horder, ?_, ht.2.2.2.2.1, hnorm, hrec⟩
  exact hformula

end DomainsTest.Biology.Neuroscience.AdaptiveKalmanLearningRate
