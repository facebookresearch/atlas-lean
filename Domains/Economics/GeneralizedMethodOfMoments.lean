/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Generalized method of moments model and estimator

The GMM moment model, its sample moment vector and quadratic criterion, and the GMM estimator as
a minimizer of the criterion over the parameter space.

Sources: Lars Peter Hansen, "Large Sample Properties of Generalized Method of
Moments Estimators", Econometrica 50(4):1029–1054, 1982,
doi:10.2307/1912775, Section 2 (pp. 1030–1034); Whitney K. Newey and Daniel
McFadden, "Chapter 36: Large sample estimation and hypothesis testing", Handbook
of Econometrics, Vol. 4, Elsevier, 1994, pp. 2111–2245,
doi:10.1016/S1573-4412(05)80005-4, Section 1.2 (pp. 2116–2118).
-/

open MeasureTheory
open scoped BigOperators

@[expose] public section

namespace MathlibExt.Economics.GeneralizedMethodOfMoments

/-- **GMM moment model.** A generalized method of moments (GMM) moment model: a parameter space
$\mathrm{Theta}\subseteq\mathbb{R}^k$ ($k\ge1$), a sample space `W`, stationary ergodic observations
$\mathrm{Wobs}(i)=X\circ T^{i}$ ($i\ge0$), the orbit of a base observation $X$ under a
measure-preserving ergodic shift `T`, a jointly measurable moment function `g` with values in
$\mathbb{R}^m$, $m\ge k$ ($m=k$ is just-identified; $m>k$ is overidentified), integrable at every
parameter in `Theta`, a true parameter `theta0` satisfying global identification, and random
symmetric positive-semidefinite weighting matrices $\mathrm{wHat}(n)$, $n\in\mathbb{N}$, converging
in probability to a deterministic symmetric positive-definite `wLim`. -/
structure GMMMomentModel (W : Type*) [MeasurableSpace W] (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- Number of parameters. -/
  k : ℕ
  /-- Number of moment restrictions. -/
  m : ℕ
  /-- At least one parameter. -/
  hk : 1 ≤ k
  /-- At least as many moments as parameters. -/
  hkm : k ≤ m
  /-- The parameter space `Θ ⊆ ℝᵏ`. -/
  Theta : Set (Fin k → ℝ)
  /-- The base observation; `Wobs i = X ∘ T^[i]`. -/
  X : Ω → W
  /-- The base observation is a random variable. -/
  hX_meas : Measurable X
  /-- The measure-preserving ergodic shift. -/
  T : Ω → Ω
  /-- The shift is ergodic (hence measure-preserving, so the observations are
  stationary and ergodic). -/
  hT_ergodic : Ergodic T μ
  /-- The observations, indexed by `ℕ`. -/
  Wobs : ℕ → Ω → W
  /-- The observations are the orbit of `X` under `T`. -/
  hWobs_eq : ∀ i ω, Wobs i ω = X (T^[i] ω)
  /-- Each observation is a random variable. -/
  hWobs_meas : ∀ i, Measurable (Wobs i)
  /-- The moment function `g : 𝓦 × Θ → ℝᵐ`, totalized to all of `ℝᵏ`. -/
  g : W → (Fin k → ℝ) → (Fin m → ℝ)
  /-- The moment function is jointly measurable on `𝓦 × Θ`. -/
  hg_meas : Measurable (fun p : W × Theta => g p.1 p.2)
  /-- The moments are integrable at every parameter. -/
  hg_int : ∀ i, ∀ θ ∈ Theta, Integrable (fun ω => g (Wobs i ω) θ) μ
  /-- The true parameter. -/
  theta0 : Fin k → ℝ
  /-- The true parameter lies in the parameter space. -/
  htheta0 : theta0 ∈ Theta
  /-- Global identification: the population moments vanish exactly at `theta0`. -/
  hident : ∀ i, ∀ θ ∈ Theta, ((∫ ω, g (Wobs i ω) θ ∂μ) = 0) ↔ θ = theta0
  /-- The random weighting matrices. -/
  wHat : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ
  /-- The weighting matrices are random (entrywise measurable). -/
  hwHat_meas : ∀ n p q, Measurable (fun ω => wHat n ω p q)
  /-- Each weighting matrix is symmetric positive-semidefinite. -/
  hwHat_psd : ∀ n ω, (wHat n ω).PosSemidef
  /-- The deterministic positive-definite limit of the weighting matrices. -/
  wLim : Matrix (Fin m) (Fin m) ℝ
  /-- The limit weighting matrix is symmetric positive-definite. -/
  hwLim : wLim.PosDef
  /-- The weighting matrices converge in probability to `wLim`, entrywise. -/
  hwHat_conv : ∀ p q,
    TendstoInMeasure μ (fun n ω => wHat n ω p q) Filter.atTop (fun _ => wLim p q)

/-- **Just-identified model.** The model is just-identified when its number $m$ of moment
restrictions equals its number $k$ of parameters, $m=k$. -/
def JustIdentified {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : GMMMomentModel W Ω μ) : Prop :=
  M.m = M.k

/-- **Overidentified model.** The model is overidentified when its number $m$ of moment restrictions
exceeds its number $k$ of parameters, $m>k$. -/
def Overidentified {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : GMMMomentModel W Ω μ) : Prop :=
  M.k < M.m

/-- **GMM sample moment.** For a sample size $n$ and a parameter $\theta$, the sample moment vector
$\bar g_n(\theta)=\frac{1}{n}\sum_i g(W_i,\theta)$ of the moment function $g$ over the observations
$W_i$, $i<n$. -/
noncomputable def gmmSampleMoment {W : Type*} [MeasurableSpace W] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : GMMMomentModel W Ω μ) (n : ℕ) (θ : Fin M.k → ℝ) (ω : Ω) : Fin M.m → ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M.g (M.Wobs i ω) θ

/-- **GMM criterion.** For a sample size $n$ and a parameter $\theta$, the GMM quadratic criterion
$\hat Q_n(\theta)=\bar g_n(\theta)^\top\hat W_n\,\bar g_n(\theta)$, with $\bar g_n(\theta)$ the
sample moment vector and $\hat W_n$ the $n$-th weighting matrix. -/
noncomputable def gmmCriterion {W : Type*} [MeasurableSpace W] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : GMMMomentModel W Ω μ) (n : ℕ) (θ : Fin M.k → ℝ) (ω : Ω) : ℝ :=
  dotProduct (gmmSampleMoment M n θ ω)
    (Matrix.mulVec (M.wHat n ω) (gmmSampleMoment M n θ ω))

/-- **GMM estimator.** A parameter `θ` is a GMM estimator at sample size `n` and outcome `ω` when
$\theta\in\Theta$, the parameter space, and it minimizes the quadratic criterion over $\Theta$. -/
def IsGMMEstimator {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : GMMMomentModel W Ω μ) (n : ℕ) (ω : Ω) (θ : Fin M.k → ℝ) : Prop :=
  θ ∈ M.Theta ∧ IsMinOn (fun θ => gmmCriterion M n θ ω) M.Theta θ

end MathlibExt.Economics.GeneralizedMethodOfMoments
