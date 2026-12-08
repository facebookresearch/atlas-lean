/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Moments.Covariance

namespace WantedExt.Physics

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.Sequence.KalmanFilter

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
public theorem_wanted josephFormCovariance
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

end WantedExt.Physics
