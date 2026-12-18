/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.CommunityInvasion.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Kolmogorov community generator and affine invasion rates -/

open MeasureTheory Filter Set Matrix
open scoped Topology NNReal

@[expose] public section

namespace Domains.Biology.Ecology.CommunityInvasion

/-- Ambient coordinates of a community diffusion, with species first and auxiliary variables
second. The indexing is shared by the covariance, drift, and noise amplitudes.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §3, (3.1)](https://arxiv.org/abs/2007.09025v2). -/
abbrev Ambient (n k : ℕ) := Fin (n + k) → ℝ

variable {n k : ℕ}

/-- The embedding of the community state into its Euclidean ambient coordinates.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §3, (3.1)](https://arxiv.org/abs/2007.09025v2). -/
def coordinates (z : State n k) : Ambient n k := Fin.append (fun i => (z.1 i : ℝ)) z.2

/-- Coefficients of the community diffusion. `Γ` multiplies independent Brownian coordinates
by its transpose; all species, auxiliary, and cross covariances are allowed.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §3, (3.1)](https://arxiv.org/abs/2007.09025v2). -/
structure Diffusion (n k : ℕ) where
  /-- Species per-capita drift. -/
  f : Fin n → State n k → ℝ
  /-- Species per-capita diffusion amplitude. -/
  g : Fin n → State n k → ℝ
  /-- Auxiliary drift. -/
  u : Fin k → State n k → ℝ
  /-- Auxiliary diffusion amplitude. -/
  h : Fin k → State n k → ℝ
  /-- Brownian mixing matrix, before the transpose in the SDE. -/
  Γ : Matrix (Fin (n + k)) (Fin (n + k)) ℝ

variable (D : Diffusion n k)

/-- Covariance of the correlated Brownian driver, rather than of the state increment.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §3, following (3.1)](https://arxiv.org/abs/2007.09025v2). -/
def covariance : Matrix (Fin (n + k)) (Fin (n + k)) ℝ := D.Γ.transpose * D.Γ

/-- Each coordinate variance is the squared Euclidean norm of its column of `Γ`.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §3, following (3.1)](https://arxiv.org/abs/2007.09025v2).

The scalar expansion is derived here. -/
theorem covariance_diag (i : Fin (n + k)) : covariance D i i = ∑ j, D.Γ j i ^ 2 := by
  simp only [covariance, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

/-- Drift vector of the state; species per-capita coefficients are multiplied by density.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, equation (3.1)](https://arxiv.org/abs/2007.09025v2). -/
def drift (z : State n k) : Ambient n k :=
  Fin.append (fun i => (z.1 i : ℝ) * D.f i z) (fun j => D.u j z)

/-- Amplitudes multiplying the correlated Brownian driver. Only species coordinates carry
an extra factor of density.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, equation (3.1)](https://arxiv.org/abs/2007.09025v2). -/
def amplitude (z : State n k) : Ambient n k :=
  Fin.append (fun i => (z.1 i : ℝ) * D.g i z) (fun j => D.h j z)

/-- Generator on ambient smooth test functions, with the full ordered sum over covariance
entries. For a species/auxiliary pair the mixed derivative is counted twice before the
factor `1/2` is applied. This follows the SDE rather than the printed mixed-term expansion.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, equation (3.1) and §3 generator](https://arxiv.org/abs/2007.09025v2).

The mixed-term convention is derived here from the SDE's covariance. -/
noncomputable def generator (v : Ambient n k → ℝ) (z : State n k) : ℝ :=
  (∑ i, drift D z i * fderiv ℝ v (coordinates z) (Pi.single i 1)) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, amplitude D z i * amplitude D z j * covariance D i j *
      fderiv ℝ (fun w => fderiv ℝ v w (Pi.single i 1)) (coordinates z) (Pi.single j 1)

/-- Itô log drift of a present species. The diagonal covariance entry is that of its
Brownian driver, not the variance of the density increment.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §3, expected per-capita growth](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def logDrift (i : Fin n) (z : State n k) : ℝ :=
  D.f i z - covariance D (Fin.castAdd k i) (Fin.castAdd k i) * D.g i z ^ 2 / 2

/-- The continuous-time invasion rate, interpreted as an expectation when the corrected
per-capita drift is integrable under the stationary law.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §3 and Proposition 3.1](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def diffusionRate (μ : ProbabilityMeasure (State n k)) (i : Fin n) : ℝ :=
  ∫ z, logDrift D i z ∂(μ : Measure (State n k))

/-- Euclidean length of the density vector. The other state variables are not included.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Assumptions 2.1 and 3.1](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def densityLength (z : State n k) : ℝ := Real.sqrt (∑ i, (z.1 i : ℝ) ^ 2)

/-- Euclidean length of all state coordinates, used for the coercivity limit.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Assumptions 2.1 and 3.1](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def stateLength (z : State n k) : ℝ := Real.sqrt (∑ i, coordinates z i ^ 2)

/-- The species growth control appearing in the continuous-time Lyapunov inequality.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Assumption 3.1](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def growthControl (z : State n k) : ℝ := ∑ i, (1 + |D.f i z| + D.g i z ^ 2)

/-- Continuous-time coefficient and Lyapunov assumptions. `V` is represented by its smooth
ambient extension on the closed population state space.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Assumption 3.1](https://arxiv.org/abs/2007.09025v2). -/
structure DiffusionHypotheses (V : Ambient n k → ℝ) : Prop where
  /-- Local Lipschitz regularity of the species drift and noise. -/
  species : ∀ i, LocallyLipschitz (D.f i) ∧ LocallyLipschitz (D.g i)
  /-- Local Lipschitz regularity of the auxiliary drift and noise. -/
  auxiliary : ∀ j, LocallyLipschitz (D.u j) ∧ LocallyLipschitz (D.h j)
  /-- Twice continuously differentiable Lyapunov function. -/
  smooth : ContDiff ℝ 2 V
  /-- The Lyapunov function is at least one, coercive, and controls a positive moment of density. -/
  size : ∃ p : ℝ, 0 < p ∧ (∀ z, 1 ≤ V (coordinates z) ∧ densityLength z ^ p ≤ V (coordinates z)) ∧
    Tendsto (fun z => V (coordinates z)) (comap stateLength atTop) atTop
  /-- Printed Lyapunov bound; it does not require negative drift at large auxiliary states. -/
  dissipative : ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ z,
    generator D V z ≤ (C - γ * growthControl D z) * V (coordinates z)

/-- A component of the stochastic differential of the Lyapunov function relative to the
correlated drivers of (3.1), prior to applying `Γ`.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, equation (3.1) and Assumption 3.2](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def lyapunovNoise (V : Ambient n k → ℝ) (z : State n k) : Ambient n k :=
  fun i => fderiv ℝ V (coordinates z) (Pi.single i 1) * amplitude D z i

/-- The signed-sum fluctuation inequality as printed. Cancellation between driver
coordinates means this is not in general a bound on the martingale norm.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Assumption 3.2](https://arxiv.org/abs/2007.09025v2). -/
def PrintedFluctuationControl (V : Ambient n k → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z, |∑ i, lyapunovNoise D V z i| ≤ C * V (coordinates z) * growthControl D z

/-- Coordinatewise fluctuation control in the independent Brownian basis, after mixing.
This is the martingale-norm condition, not the potentially cancelling signed sum in print.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, equation (3.1) and Assumption 3.2](https://arxiv.org/abs/2007.09025v2).

This covariance-aware formulation is derived here from the stochastic differential of `V`. -/
def DiffusionFluctuationControl (V : Ambient n k → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z,
    Real.sqrt (∑ i, ((D.Γ *ᵥ lyapunovNoise D V z) i) ^ 2) ≤
      C * V (coordinates z) * growthControl D z

/-- Each species' stationary mean density, used in the affine Lotka–Volterra rate equations
when the coordinate is integrable.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Remark 3.3](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def meanDensities (μ : ProbabilityMeasure (State n k)) (j : Fin n) : ℝ :=
  ∫ z, (z.1 j : ℝ) ∂(μ : Measure (State n k))

/-- An affine corrected drift integrates to the corresponding matrix row at the mean densities.
The constant includes any constant environmental Itô correction.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Remark 3.3](https://arxiv.org/abs/2007.09025v2).

The matrix identity is derived here by linearity of integration. -/
theorem diffusionRate_affine (μ : ProbabilityMeasure (State n k)) (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (hi : ∀ j, Integrable (fun z => (z.1 j : ℝ)) (μ : Measure (State n k)))
    (ha : ∀ i z, logDrift D i z = c i + ∑ j, A i j * (z.1 j : ℝ)) (i : Fin n) :
    diffusionRate D μ i = c i + (A *ᵥ meanDensities μ) i := by
  have hsum (j : Fin n) : Integrable (fun z => A i j * (z.1 j : ℝ)) (μ : Measure (State n k)) :=
    (hi j).const_mul (A i j)
  have heq : logDrift D i = fun z => c i + ∑ j, A i j * (z.1 j : ℝ) := funext (ha i)
  rw [diffusionRate, heq,
    integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hsum j)),
    integral_finsetSum _ (fun j _ => hsum j)]
  simp [Matrix.mulVec, dotProduct, meanDensities, integral_const_mul]

/-- For an affine corrected drift, the resident means solve the corresponding zero-rate
linear equations, and absent species have mean zero. This isolates the system of equations
that must be solved before computing rates of outsiders.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Proposition 3.1 and Remark 3.3](https://arxiv.org/abs/2007.09025v2).

The linear system is derived here using resident rate balance and the face's support. -/
theorem resident_mean_equations (μ : ProbabilityMeasure (State n k)) (I : Finset (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hi : ∀ j, Integrable (fun z => (z.1 j : ℝ)) (μ : Measure (State n k)))
    (ha : ∀ i z, logDrift D i z = c i + ∑ j, A i j * (z.1 j : ℝ))
    (hface : (μ : Measure (State n k)) (face I) = 1)
    (hzero : ∀ i ∈ I, diffusionRate D μ i = 0) :
    (∀ i ∈ I, (A *ᵥ meanDensities μ) i = -c i) ∧
      ∀ j ∉ I, meanDensities μ j = 0 := by
  refine ⟨fun i hi' => ?_, fun j hj => ?_⟩
  · have h := hzero i hi'
    rw [diffusionRate_affine D μ A c hi ha] at h
    linarith
  · have hf : ∀ᵐ z ∂(μ : Measure (State n k)), z ∈ face I :=
      ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_face I)).mpr hface)
    have heq : (fun z : State n k => (z.1 j : ℝ)) =ᵐ[(μ : Measure (State n k))] fun _ => 0 := by
      filter_upwards [hf] with z hz
      simp [(hz.1 j hj)]
    unfold meanDensities
    rw [integral_congr_ae heq]
    exact integral_zero _ _

end Domains.Biology.Ecology.CommunityInvasion
