/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Moments.Covariance

/-! # Kalman linear MMSE optimality without Gaussianity -/

namespace WantedExt.Physics

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.Sequence.KalmanFilter
open scoped BigOperators Matrix.Norms.Elementwise

/-- Affine estimators from a finite observation history, with arbitrary matrix coefficients. -/
@[expose] public def affineHistorySpace {Ω n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {k : ℕ}
    (Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p) : Set (Ω → EuclideanSpace ℝ n) :=
  {Y | ∃ (a : EuclideanSpace ℝ n) (L : Fin (k + 1) → Matrix n p ℝ),
    Y = fun ω => a + ∑ j, toEuclideanLin (L j) (Z j ω)}

/-- For a discrete-time linear system on a probability space, square-integrable initial state
and centered process and measurement noises need only be mutually uncorrelated. Their
covariances are `P₀`, `Q k` and `R k`, with `P₀` and `Q k` positive semidefinite and `R k`
positive definite. No Gaussian law or independence is assumed. The system equations hold almost
surely. Finite index types express finite-dimensional real state, process and observation spaces.

The algebraic recursion `predictedBelief` / `filteredBelief`, initialized with `⟨m₀, P₀⟩`, uses
the existing `gain` and covariance update whose Schur form is `update_cov_eq`. The observation
operator here is `H k : Matrix p n ℝ`; its transpose is passed to the history API, which itself
transposes its argument. Prediction at time zero uses the empty history; filtering at time `k`
includes the observation at `k`. Covariance parameters are evaluated at the zero history.

The innovation covariance is positive definite and equals the innovation second moment.
Innovations are centered and pairwise uncorrelated and generate the same affine estimator space
as observations through the current time. The filtered estimate belongs to this space, its error
is centered and orthogonal to every current or past observation, and its error second moment is
the filtered covariance parameter. Every affine competitor has a larger error second moment in
Loewner order. Equality of mean squared Euclidean error with the filtered covariance trace holds
exactly for competitors equal to the filtered estimate almost surely. Error second moments are
uncentered outer products, so the comparison includes the bias of an affine competitor.

Sources: R. E. Kalman, *A New Approach to Linear Filtering and Prediction Problems*, Journal of
Basic Engineering 82(1) (1960), 35–45, https://doi.org/10.1115/1.3662552, for linear filtering by
orthogonal projection. For the recursion and one-step gain optimization, see T. D. Barfoot, *State
Estimation for Robotics*, Cambridge University Press (2017), §3.3, pp. 58–70, especially equations
(3.129)–(3.135), https://doi.org/10.1017/9781316671528. -/
public theorem_wanted kalman_linearMMSE_optimality {Ω n r p : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Matrix n n ℝ) (G : ℕ → Matrix n r ℝ) (H : ℕ → Matrix p n ℝ)
    (Q : ℕ → Matrix r r ℝ) (R : ℕ → Matrix p p ℝ)
    (m₀ : EuclideanSpace ℝ n) (P₀ : Matrix n n ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ n) (w : ℕ → Ω → EuclideanSpace ℝ r)
    (v z : ℕ → Ω → EuclideanSpace ℝ p)
    (hx₀ : MemLp (x 0) 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (hv : ∀ k, MemLp (v k) 2 μ)
    (hx : ∀ k, x (k + 1) =ᵐ[μ] fun ω =>
      toEuclideanLin (F k) (x k ω) + toEuclideanLin (G k) (w k ω))
    (hz : ∀ k, z k =ᵐ[μ] fun ω => toEuclideanLin (H k) (x k ω) + v k ω)
    (hm₀ : ∫ ω, x 0 ω ∂μ = m₀)
    (hP₀ : ∀ i j, covariance (fun ω => x 0 ω i) (fun ω => x 0 ω j) μ = P₀ i j)
    (hP₀_nonneg : P₀.PosSemidef)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hv_mean : ∀ k, ∫ ω, v k ω ∂μ = 0)
    (hQ : ∀ k i j, covariance (fun ω => w k ω i) (fun ω => w k ω j) μ = Q k i j)
    (hR : ∀ k i j, covariance (fun ω => v k ω i) (fun ω => v k ω j) μ = R k i j)
    (hQ_nonneg : ∀ k, (Q k).PosSemidef) (hR_pos : ∀ k, (R k).PosDef)
    (hxw : ∀ k i j, covariance (fun ω => x 0 ω i) (fun ω => w k ω j) μ = 0)
    (hxv : ∀ k i j, covariance (fun ω => x 0 ω i) (fun ω => v k ω j) μ = 0)
    (hww : ∀ k l, k ≠ l → ∀ i j,
      covariance (fun ω => w k ω i) (fun ω => w l ω j) μ = 0)
    (hvv : ∀ k l, k ≠ l → ∀ i j,
      covariance (fun ω => v k ω i) (fun ω => v l ω j) μ = 0)
    (hwv : ∀ k l i j, covariance (fun ω => w k ω i) (fun ω => v l ω j) μ = 0) :
    let b₀ : Belief n := ⟨m₀, P₀⟩
    let prior : ℕ → Ω → Belief n := fun k ω =>
      predictedBelief F G Q (fun j => (H j)ᵀ) R b₀ k (fun j => z j ω)
    let posterior : ℕ → Ω → Belief n := fun k ω =>
      filteredBelief F G Q (fun j => (H j)ᵀ) R b₀ k (fun j => z j ω)
    let xhat : ℕ → Ω → EuclideanSpace ℝ n := fun k ω => (posterior k ω).mean
    let Pminus : ℕ → Matrix n n ℝ := fun k =>
      (predictedBelief F G Q (fun j => (H j)ᵀ) R b₀ k 0).cov
    let Pplus : ℕ → Matrix n n ℝ := fun k =>
      (filteredBelief F G Q (fun j => (H j)ᵀ) R b₀ k 0).cov
    let innovation : ℕ → Ω → EuclideanSpace ℝ p := fun k ω =>
      z k ω - toEuclideanLin (H k) (prior k ω).mean
    let S : ℕ → Matrix p p ℝ := fun k => H k * Pminus k * (H k)ᵀ + R k
    let secondMoment : (Ω → EuclideanSpace ℝ n) → Matrix n n ℝ := fun e =>
      ∫ ω, vecMulVec (e ω).ofLp (e ω).ofLp ∂μ
    ∀ k,
      (S k).PosDef ∧
      S k = ∫ ω, vecMulVec (innovation k ω).ofLp (innovation k ω).ofLp ∂μ ∧
      (∀ j : Fin (k + 1), ∫ ω, innovation j ω ∂μ = 0) ∧
      (∀ i j : Fin (k + 1), i ≠ j →
        ∫ ω, vecMulVec (innovation i ω).ofLp (innovation j ω).ofLp ∂μ = 0) ∧
      (∀ d : ℕ, affineHistorySpace (n := Fin d) (fun j : Fin (k + 1) => innovation j) =
        affineHistorySpace (n := Fin d) (fun j : Fin (k + 1) => z j)) ∧
      xhat k ∈ affineHistorySpace (fun j : Fin (k + 1) => z j) ∧
      (∫ ω, x k ω - xhat k ω ∂μ = 0) ∧
      (∀ j : Fin (k + 1),
        ∫ ω, vecMulVec (x k ω - xhat k ω).ofLp (z j ω).ofLp ∂μ = 0) ∧
      Pplus k = secondMoment (fun ω => x k ω - xhat k ω) ∧
      ∀ (a : EuclideanSpace ℝ n) (L : Fin (k + 1) → Matrix n p ℝ),
        let competitor : Ω → EuclideanSpace ℝ n :=
          fun ω => a + ∑ j, toEuclideanLin (L j) (z j ω)
        (secondMoment (fun ω => x k ω - competitor ω) - Pplus k).PosSemidef ∧
        ((∫ ω, ‖x k ω - competitor ω‖ ^ 2 ∂μ) = (Pplus k).trace ↔
          competitor =ᵐ[μ] xhat k)

end WantedExt.Physics
