/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Physics.JosephFormCovariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Joseph-form covariance tests

A scalar corollary with unit prior and noise covariances checks the posterior error,
exact covariance, symmetry, positive semidefiniteness, and optimal-gain stationarity.
The gain `2` distinguishes arbitrary-gain Joseph form from the optimal simplification;
the optimal gain `1 / 2` yields covariance `1 / 2` and agrees with `update`.
A two-dimensional projection with singular innovation covariance also preserves PSD.
A rectangular observation with non-diagonal prior covariance checks the gain and
stationarity, the Joseph simplification, and agreement with `update`.

Source: T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press,
2017, Chapter 3, §3.3.4, (3.131)–(3.135), pp. 69–70,
https://doi.org/10.1017/9781316671528.
-/

namespace CSLibExtTest.Physics.JosephFormCovariance

open Matrix MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.Sequence.KalmanFilter

private theorem scalar_covariance_and_stationarity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x xPrior v : Ω → EuclideanSpace ℝ (Fin 1))
    (hPrior₂ : ∀ i, MemLp (fun ω => (x ω - xPrior ω) i) 2 μ)
    (hNoise₂ : ∀ j, MemLp (fun ω => v ω j) 2 μ)
    (hPriorMean : ∀ i, (∫ ω, (x ω - xPrior ω) i ∂μ) = 0)
    (hNoiseMean : ∀ j, (∫ ω, v ω j ∂μ) = 0)
    (hPriorCov : ∀ i j,
      cov[fun ω => (x ω - xPrior ω) i, fun ω => (x ω - xPrior ω) j; μ] =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
    (hNoiseCov : ∀ i j, cov[fun ω => v ω i, fun ω => v ω j; μ] =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
    (hUncorrelated : ∀ i j,
      cov[fun ω => (x ω - xPrior ω) i, fun ω => v ω j; μ] = 0) :
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    let J := fun (K : Matrix (Fin 1) (Fin 1) ℝ) =>
      (1 - K * I) * I * (1 - K * I)ᵀ + K * I * Kᵀ
    let error := fun (K : Matrix (Fin 1) (Fin 1) ℝ) ω =>
      x ω - (xPrior ω + toEuclideanLin K
        (toEuclideanLin I (x ω) + v ω - toEuclideanLin I (xPrior ω)))
    (∀ ω, error ((2 : ℝ) • I) ω =
      toEuclideanLin (-I) (x ω - xPrior ω) - toEuclideanLin ((2 : ℝ) • I) (v ω)) ∧
    (Matrix.of fun i j => cov[fun ω => error ((2 : ℝ) • I) ω i,
      fun ω => error ((2 : ℝ) • I) ω j; μ]) = (5 : ℝ) • I ∧
    (J ((2 : ℝ) • I)).IsSymm ∧ (J ((2 : ℝ) • I)).PosSemidef ∧
    J ((2 : ℝ) • I) ≠ (1 - ((2 : ℝ) • I) * I) * I ∧
    HasFDerivAt (𝕜 := ℝ) J 0 ((1 / 2 : ℝ) • I) ∧
    J ((1 / 2 : ℝ) • I) = (1 / 2 : ℝ) • I ∧
    J ((1 / 2 : ℝ) • I) = (update I I 0 (⟨0, I⟩ : Belief (Fin 1))).cov := by
  dsimp only
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  let J := fun (K : Matrix (Fin 1) (Fin 1) ℝ) =>
    (1 - K * I) * I * (1 - K * I)ᵀ + K * I * Kᵀ
  have h := CSLibExt.Physics.josephFormCovariance μ x xPrior v I I I
    hPrior₂ hNoise₂ hPriorMean hNoiseMean hPriorCov hNoiseCov hUncorrelated
    Matrix.PosSemidef.one Matrix.PosSemidef.one
  have htwo : J ((2 : ℝ) • I) = (5 : ℝ) • I := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [J, I, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_one]
  have herror : (1 - ((2 : ℝ) • I) * I) = -I := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [I, Matrix.mul_apply, Matrix.one_apply, Matrix.ofNat_apply, Fin.sum_univ_one]
  have hhalf : (1 - ((1 / 2 : ℝ) • I) * I) * I = (1 / 2 : ℝ) • I := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [I, Matrix.mul_apply, Matrix.one_apply, Matrix.ofNat_apply, Fin.sum_univ_one]
  have hi : (I + I)⁻¹ = (1 / 2 : ℝ) • I := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    norm_num [I, Matrix.mul_apply, Matrix.one_apply, Matrix.ofNat_apply, Fin.sum_univ_one]
  have hgain : gain I I (⟨0, I⟩ : Belief (Fin 1)) = (1 / 2 : ℝ) • I := by
    simpa only [gain, I, Matrix.transpose_one, Matrix.one_mul] using hi
  have hinv : IsUnit (I * I * Iᵀ + I).det := by
    norm_num [I, Matrix.det_fin_one, Matrix.one_mul, Matrix.transpose_one, Matrix.ofNat_apply]
  obtain ⟨he, hc, hs, hp⟩ := h.1 ((2 : ℝ) • I)
  obtain ⟨hd, hv, hu⟩ := h.2 hinv
  simp only [hgain] at hd hv hu
  refine ⟨?_, hc.trans htwo, hs, hp, ?_, hd, hv.trans hhalf, hu⟩
  · simpa only [herror] using he
  · intro heq
    have heq' : J ((2 : ℝ) • I) = (1 - ((2 : ℝ) • I) * I) * I := heq
    have hentry' := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) (htwo.symm.trans heq')
    norm_num [I, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one] at hentry'

private theorem singular_innovation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → EuclideanSpace ℝ (Fin 2))
    (h₂ : ∀ i, MemLp (fun ω => x ω i) 2 μ)
    (hm : ∀ i, (∫ ω, x ω i ∂μ) = 0)
    (hc : ∀ i j, cov[fun ω => x ω i, fun ω => x ω j; μ] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i => if i = 0 then 1 else 0)
    let K : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let J := (1 - K * H) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - K * H)ᵀ
    ¬IsUnit (H * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Hᵀ).det ∧
    (Matrix.of fun i j =>
      cov[fun ω => (x ω - toEuclideanLin K (toEuclideanLin H (x ω))) i,
        fun ω => (x ω - toEuclideanLin K (toEuclideanLin H (x ω))) j; μ]) = 1 ∧
    J.IsSymm ∧ J.PosSemidef := by
  dsimp only
  let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i => if i = 0 then 1 else 0)
  let K : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have h := CSLibExt.Physics.josephFormCovariance μ x (fun _ => 0) (fun _ => 0)
    1 0 H (by simpa only [sub_zero] using h₂) (fun _ => memLp_const 0)
    (by simpa only [sub_zero] using hm) (fun _ => by simp)
    (by simpa only [sub_zero] using hc) (fun _ _ => by simp) (fun _ _ => by simp)
    Matrix.PosSemidef.one Matrix.PosSemidef.zero
  have hsing : ¬IsUnit (H * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Hᵀ).det := by
    norm_num [H, Matrix.det_fin_two, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
  have hj : (1 - K * H) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - K * H)ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, K, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.transpose_apply, Fin.sum_univ_two]
  obtain ⟨_, hcov, hs, hp⟩ := h.1 K
  simp only [map_zero, add_zero, zero_add, sub_zero, Matrix.mul_zero, Matrix.zero_mul] at hcov hs hp
  exact ⟨hsing, hcov.trans hj, hs, hp⟩

private theorem rectangular_innovation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x xPrior : Ω → EuclideanSpace ℝ (Fin 2)) (v : Ω → EuclideanSpace ℝ (Fin 1))
    (hPrior₂ : ∀ i, MemLp (fun ω => (x ω - xPrior ω) i) 2 μ)
    (hNoise₂ : ∀ j, MemLp (fun ω => v ω j) 2 μ)
    (hPriorMean : ∀ i, (∫ ω, (x ω - xPrior ω) i ∂μ) = 0)
    (hNoiseMean : ∀ j, (∫ ω, v ω j ∂μ) = 0)
    (hPriorCov : ∀ i j,
      cov[fun ω => (x ω - xPrior ω) i, fun ω => (x ω - xPrior ω) j; μ] =
        if i = j then 2 else 1)
    (hNoiseCov : ∀ i j, cov[fun ω => v ω i, fun ω => v ω j; μ] = 3)
    (hUncorrelated : ∀ i j,
      cov[fun ω => (x ω - xPrior ω) i, fun ω => v ω j; μ] = 0) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 2 else 1
    let H : Matrix (Fin 1) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 2
    let R : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
    let K : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 4 / 17 else 5 / 17
    let C : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      if i = j then (if i = 0 then 18 / 17 else 9 / 17) else -3 / 17
    let J := fun (L : Matrix (Fin 2) (Fin 1) ℝ) =>
      (1 - L * H) * P * (1 - L * H)ᵀ + L * R * Lᵀ
    gain H R (⟨0, P⟩ : Belief (Fin 2)) = K ∧
    HasFDerivAt (𝕜 := ℝ) J 0 K ∧
    J K = (1 - K * H) * P ∧ J K = C ∧
    J K = (update H R 0 (⟨0, P⟩ : Belief (Fin 2))).cov := by
  dsimp only
  let P : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 2 else 1
  let H : Matrix (Fin 1) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 2
  let R : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
  let K : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 4 / 17 else 5 / 17
  let C : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
    if i = j then (if i = 0 then 18 / 17 else 9 / 17) else -3 / 17
  let A : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ => 1
  have hP : P.PosSemidef := by
    have hA : (A * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Aᴴ).PosSemidef :=
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same A
    have h := (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef).add hA
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        A * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Aᴴ = P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply] <;>
        norm_num [P, A, Matrix.one_apply, Fin.sum_univ_one]
    rwa [heq] at h
  have hR : R.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 3)
  have h := CSLibExt.Physics.josephFormCovariance μ x xPrior v P R H
    hPrior₂ hNoise₂ hPriorMean hNoiseMean hPriorCov
    (by intro i j; fin_cases i; fin_cases j; simpa [R] using hNoiseCov 0 0)
    hUncorrelated hP hR
  have hs : H * P * Hᵀ + R = (17 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    norm_num [P, H, R, Matrix.one_apply, Fin.sum_univ_two]
  have hi : (H * P * Hᵀ + R)⁻¹ = (1 / 17 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hs]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one]
  have hgain : gain H R (⟨0, P⟩ : Belief (Fin 2)) = K := by
    simp only [gain, hi]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] <;>
      norm_num [P, H, K, Matrix.one_apply, Fin.sum_univ_one, Fin.sum_univ_two]
  have hinv : IsUnit (H * P * Hᵀ + R).det := by
    rw [hs]
    norm_num [Matrix.det_fin_one, Matrix.one_apply]
  have hvalue : (1 - K * H) * P = C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.sub_apply] <;>
      norm_num [P, H, K, C, Matrix.one_apply, Fin.sum_univ_one, Fin.sum_univ_two]
  obtain ⟨hd, hv, hu⟩ := h.2 hinv
  simp only [hgain] at hd hv hu
  exact ⟨hgain, hd, hv, hv.trans hvalue, hu⟩

end CSLibExtTest.Physics.JosephFormCovariance
