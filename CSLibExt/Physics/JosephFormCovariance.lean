/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Joseph-form covariance

For finite-dimensional real state and measurement spaces under a probability measure,
assume the prior error and measurement noise have square-integrable coordinates,
zero means, and zero cross-covariances, with positive semidefinite covariances `P` and `R`.
For every gain `K`, the posterior-error covariance is the Joseph form
`J K = (I - K H) P (I - K H)ᵀ + K R Kᵀ`, which is symmetric positive semidefinite.
If `H P Hᵀ + R` is invertible, the matrix-valued derivative of `J` with respect to `K`
vanishes at the Kalman gain `Kstar = gain H R ⟨0, P⟩`, and
`J Kstar = (I - Kstar H) P`, the covariance of `update`.

Source: T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press,
2017, Chapter 3, §3.3.4, (3.131)–(3.135), pp. 69–70,
https://doi.org/10.1017/9781316671528.
-/

namespace CSLibExt.Physics

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.Sequence.KalmanFilter

private theorem linear_covariance
    {Ω m n p q : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype p]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → n → ℝ) (Y : Ω → p → ℝ)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (A : Matrix m n ℝ) (B : Matrix q p ℝ) (i : m) (j : q) :
    cov[fun ω => ∑ a, A i a * X ω a, fun ω => ∑ b, B j b * Y ω b; μ] =
      (A * (Matrix.of fun a b => cov[fun ω => X ω a, fun ω => Y ω b; μ]) * Bᵀ) i j := by
  rw [covariance_fun_sum_fun_sum (fun a => (hX a).const_mul _) (fun b => (hY b).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  funext b
  congr 1
  funext a
  ring
private theorem error_identity {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (H : Matrix p n ℝ) (K : Matrix n p ℝ)
    (x xPrior : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ p) :
    x - (xPrior + toEuclideanLin K (toEuclideanLin H x + v - toEuclideanLin H xPrior)) =
      toEuclideanLin (1 - K * H) (x - xPrior) - toEuclideanLin K v := by
  simp only [toEuclideanLin, map_sub, map_add, (toLpLin_mul 2 2 2 K H), toLpLin_one,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
  abel
private theorem joseph_expansion {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] (P : Matrix n n ℝ) (R : Matrix p p ℝ)
    (H : Matrix p n ℝ) (K : Matrix n p ℝ) :
    (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ =
      P - K * (H * P) - (P * Hᵀ) * Kᵀ + K * (H * P * Hᵀ + R) * Kᵀ := by
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  abel
private theorem complete_square {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (P : Matrix n n ℝ) (R : Matrix p p ℝ)
    (H : Matrix p n ℝ) (hP : P.IsSymm) (hR : R.IsSymm)
    (hinv : IsUnit (H * P * Hᵀ + R).det) :
    let S := H * P * Hᵀ + R
    let L := P * Hᵀ * S⁻¹
    ∀ K : Matrix n p ℝ,
      (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ =
        (1 - L * H) * P + (K - L) * S * (K - L)ᵀ := by
  dsimp only
  let S := H * P * Hᵀ + R
  let L := P * Hᵀ * S⁻¹
  have hS : Sᵀ = S := by simp [S, Matrix.transpose_mul, hP.eq, hR.eq, Matrix.mul_assoc]
  have hLS : L * S = P * Hᵀ := by
    dsimp [L]
    rw [Matrix.mul_assoc, nonsing_inv_mul S hinv, Matrix.mul_one]
  have hSL : S * Lᵀ = H * P := by
    have ht := congrArg Matrix.transpose hLS
    simpa [Matrix.transpose_mul, hS, hP.eq] using ht
  intro K
  rw [joseph_expansion]
  change P - K * (H * P) - (P * Hᵀ) * Kᵀ + K * S * Kᵀ =
    (1 - L * H) * P + (K - L) * S * (K - L)ᵀ
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
  rw [Matrix.mul_assoc K S Lᵀ, Matrix.mul_assoc L S Lᵀ, hSL, hLS]
  simp only [Matrix.mul_assoc]
  abel
open scoped Matrix.Norms.Elementwise in
private theorem quadratic_derivative {n p : Type*} [Finite n] [Fintype p]
    (S : Matrix p p ℝ) (L : Matrix n p ℝ) :
    HasFDerivAt (𝕜 := ℝ) (fun K : Matrix n p ℝ => (K - L) * S * (K - L)ᵀ) 0 L := by
  let _ := Fintype.ofFinite n
  change HasFDerivAt (fun K : Matrix n p ℝ => fun i j => ((K - L) * S * (K - L)ᵀ) i j)
    (0 : Matrix n p ℝ →L[ℝ] (n → n → ℝ)) L
  refine (hasFDerivAt_pi' (Φ := fun K : Matrix n p ℝ =>
    fun i j => ((K - L) * S * (K - L)ᵀ) i j)
    (Φ' := (0 : Matrix n p ℝ →L[ℝ] (n → n → ℝ)))).mpr ?_
  intro i
  refine (hasFDerivAt_pi' (Φ := fun K : Matrix n p ℝ =>
    fun j => ((K - L) * S * (K - L)ᵀ) i j)
    (Φ' := (0 : Matrix n p ℝ →L[ℝ] (n → ℝ)))).mpr ?_
  intro j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have h : ∀ a b, HasFDerivAt (𝕜 := ℝ)
      (fun K : Matrix n p ℝ => ((K i b - L i b) * S b a) * (K j a - L j a)) 0 L := by
    intro a b
    have hf : DifferentiableAt ℝ (fun K : Matrix n p ℝ => (K i b - L i b) * S b a) L := by
      fun_prop
    have hg : DifferentiableAt ℝ (fun K : Matrix n p ℝ => K j a - L j a) L := by
      fun_prop
    convert! hf.hasFDerivAt.fun_mul hg.hasFDerivAt using 1
    ext D
    change 0 = ((L i b - L i b) * S b a) * _ + (L j a - L j a) * _
    simp
  convert! HasFDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ => h a b)) using 1
  ext D
  change 0 = (∑ a : p, ∑ b : p, (0 : Matrix n p ℝ →L[ℝ] ℝ)) D
  rw [sum_apply]
  symm
  apply Finset.sum_eq_zero
  intro a _
  rw [sum_apply]
  exact Finset.sum_eq_zero fun b _ => rfl

/-- For finite-dimensional real state and measurement spaces, let the prior error
`x - xPrior` and measurement noise `v` have square-integrable coordinates, zero means,
zero cross-covariances, and positive semidefinite covariance matrices `P` and `R`.
For the observation `z = H x + v` and every gain `K`, the linear update
`xPosterior = xPrior + K (z - H xPrior)` has error `(I - K H) (x - xPrior) - K v`.
Its covariance equals the Joseph form
`J K = (I - K H) P (I - K H)ᵀ + K R Kᵀ`, which is symmetric positive semidefinite.
If `S = H P Hᵀ + R` is invertible, the matrix-valued first derivative of `J` is zero
at the existing Kalman `gain`, and `J` there equals `(I - K H) P`, the covariance
of `update` (whose Schur expression is given by `update_cov_eq`). The auxiliary
belief has covariance `P`; its mean plays no role. Coordinatewise `MemLp` hypotheses
make the finite second moments and covariance integrals precise.

Source: T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press,
2017, Chapter 3, §3.3.4, (3.131)–(3.135), pp. 69–70,
https://doi.org/10.1017/9781316671528. The source gives the Joseph covariance in the
linear-Gaussian model and optimizes half its trace; it does not prove the
matrix-valued first-variation statement here. This target assumes only the stated
second-moment and uncorrelatedness conditions. -/
public theorem josephFormCovariance
    {Ω n p : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x xPrior : Ω → EuclideanSpace ℝ n) (v : Ω → EuclideanSpace ℝ p)
    (P : Matrix n n ℝ) (R : Matrix p p ℝ) (H : Matrix p n ℝ)
    (hPrior₂ : ∀ i, MemLp (fun ω => (x ω - xPrior ω) i) 2 μ)
    (hNoise₂ : ∀ j, MemLp (fun ω => v ω j) 2 μ)
    (hPriorMean : ∀ i, (∫ ω, (x ω - xPrior ω) i ∂μ) = 0)
    (hNoiseMean : ∀ j, (∫ ω, v ω j ∂μ) = 0)
    (hPriorCov : ∀ i j,
      cov[fun ω => (x ω - xPrior ω) i, fun ω => (x ω - xPrior ω) j; μ] = P i j)
    (hNoiseCov : ∀ i j, cov[fun ω => v ω i, fun ω => v ω j; μ] = R i j)
    (hUncorrelated : ∀ i j,
      cov[fun ω => (x ω - xPrior ω) i, fun ω => v ω j; μ] = 0)
    (hP : P.PosSemidef) (hR : R.PosSemidef) :
    let ePrior := fun ω => x ω - xPrior ω
    let z := fun ω => toEuclideanLin H (x ω) + v ω
    let xPosterior := fun (K : Matrix n p ℝ) ω =>
      xPrior ω + toEuclideanLin K (z ω - toEuclideanLin H (xPrior ω))
    let ePosterior := fun K ω => x ω - xPosterior K ω
    let J := fun (K : Matrix n p ℝ) =>
      (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ
    let b : Belief n := ⟨0, P⟩
    let Kstar := gain H R b
    (∀ K : Matrix n p ℝ,
      (∀ ω, ePosterior K ω =
        toEuclideanLin (1 - K * H) (ePrior ω) - toEuclideanLin K (v ω)) ∧
      (Matrix.of fun i j =>
        cov[fun ω => ePosterior K ω i, fun ω => ePosterior K ω j; μ]) = J K ∧
      (J K).IsSymm ∧ (J K).PosSemidef) ∧
    (IsUnit (H * P * Hᵀ + R).det →
      HasFDerivAt (𝕜 := ℝ) J 0 Kstar ∧
      J Kstar = (1 - Kstar * H) * P ∧
      J Kstar = (update H R 0 b).cov)
    := by
  classical
  have _ := hPriorMean
  have _ := hNoiseMean
  dsimp only
  constructor
  · intro K
    have he (ω : Ω) := error_identity H K (x ω) (xPrior ω) (v ω)
    have hA (A : Matrix n n ℝ) (i : n) :
        MemLp (fun ω => toEuclideanLin A (x ω - xPrior ω) i) 2 μ := by
      simpa only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct] using
        memLp_finsetSum Finset.univ (fun a _ => (hPrior₂ a).const_mul (A i a))
    have hB (B : Matrix n p ℝ) (i : n) :
        MemLp (fun ω => toEuclideanLin B (v ω) i) 2 μ := by
      simpa only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct] using
        memLp_finsetSum Finset.univ (fun a _ => (hNoise₂ a).const_mul (B i a))
    have hc (A : Matrix n n ℝ) (B : Matrix n p ℝ) (i j : n) :
        cov[fun ω => toEuclideanLin A (x ω - xPrior ω) i,
          fun ω => toEuclideanLin B (v ω) j; μ] = 0 := by
      have h := linear_covariance μ (fun ω i => (x ω - xPrior ω) i)
        (fun ω i => v ω i) hPrior₂ hNoise₂ A B i j
      have hz : (Matrix.of fun a b =>
          cov[fun ω => (x ω - xPrior ω) a, fun ω => v ω b; μ]) = (0 : Matrix n p ℝ) := by
        ext a b
        exact hUncorrelated a b
      rw [hz, Matrix.mul_zero, Matrix.zero_mul] at h
      simpa only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.zero_apply] using h
    have hpsd : ((1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (hP.mul_mul_conjTranspose_same (1 - K * H)).add
          (hR.mul_mul_conjTranspose_same K)
    refine ⟨he, ?_, hpsd.isHermitian.isSymm, hpsd⟩
    ext i j
    simp only [Matrix.of_apply]
    simp_rw [he]
    change cov[fun ω => toEuclideanLin (1 - K * H) (x ω - xPrior ω) i - toEuclideanLin K (v ω) i,
      fun ω => toEuclideanLin (1 - K * H) (x ω - xPrior ω) j - toEuclideanLin K (v ω) j; μ] = _
    rw [covariance_fun_sub_fun_sub (hA _ i) (hB _ i) (hA _ j) (hB _ j),
      hc, covariance_comm (fun ω => toEuclideanLin K (v ω) i), hc]
    have hAA := linear_covariance μ (fun ω i => (x ω - xPrior ω) i)
      (fun ω i => (x ω - xPrior ω) i) hPrior₂ hPrior₂ (1 - K * H) (1 - K * H) i j
    have hBB := linear_covariance μ (fun ω i => v ω i)
      (fun ω i => v ω i) hNoise₂ hNoise₂ K K i j
    simp only [hPriorCov] at hAA
    simp only [hNoiseCov] at hBB
    change _ = (((1 - K * H) * P * (1 - K * H)ᵀ) : Matrix n n ℝ) i j at hAA
    change _ = ((K * R * Kᵀ) : Matrix n n ℝ) i j at hBB
    simpa only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct,
      sub_zero, Matrix.add_apply] using congrArg₂ (· + ·) hAA hBB
  · intro hinv
    let L := gain H R (⟨0, P⟩ : Belief n)
    have hs := complete_square P R H hP.isHermitian.isSymm hR.isHermitian.isSymm hinv
    change ∀ K, _ = (1 - L * H) * P + (K - L) * (H * P * Hᵀ + R) * (K - L)ᵀ at hs
    have hd := quadratic_derivative (H * P * Hᵀ + R) L
    have hderiv : HasFDerivAt (𝕜 := ℝ)
        (fun K : Matrix n p ℝ => (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ) 0 L := by
      rw [show (fun K : Matrix n p ℝ =>
          (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ) =
          (fun K => (1 - L * H) * P + (K - L) * (H * P * Hᵀ + R) * (K - L)ᵀ)
          from funext hs]
      let _ : NormedAddCommGroup (Matrix n p ℝ) := Matrix.normedAddCommGroup
      let _ : NormedSpace ℝ (Matrix n p ℝ) := Matrix.normedSpace
      let _ : NormedAddCommGroup (Matrix n n ℝ) := Matrix.normedAddCommGroup
      let _ : NormedSpace ℝ (Matrix n n ℝ) := Matrix.normedSpace
      convert! HasFDerivAt.const_add ((1 - L * H) * P)
        (by exact hd : HasFDerivAt
          (fun K : Matrix n p ℝ => (K - L) * (H * P * Hᵀ + R) * (K - L)ᵀ) 0 L) using 1
    have hvalue : (1 - L * H) * P * (1 - L * H)ᵀ + L * R * Lᵀ = (1 - L * H) * P := by
      simpa only [sub_self, Matrix.zero_mul, Matrix.mul_zero, add_zero] using hs L
    exact ⟨hderiv, hvalue, hvalue⟩

end CSLibExt.Physics
