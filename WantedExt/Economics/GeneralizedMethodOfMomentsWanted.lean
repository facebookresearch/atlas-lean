/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr

open MeasureTheory
open scoped BigOperators

@[expose] public section

namespace MathlibExt.Economics.GeneralizedMethodOfMomentsWanted

/-- A generalized method of moments (GMM) moment model: a parameter space `Theta ⊆ ℝᵏ`
(`k ≥ 1`), a sample space `W`, stationary ergodic observations `Wobs i = X ∘ T^[i]`
with `T` measure-preserving and ergodic (i.i.d. is the special case of the shift on
path space with product measure), a jointly measurable moment function `g` with
`m ≥ k` (`m = k` is just-identified; `m > k` is overidentified), a true parameter
`theta0` satisfying global identification, and random symmetric positive-semidefinite
weighting matrices `wHat n` converging in probability to a deterministic symmetric
positive-definite `wLim`. -/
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

/-- The model is just-identified when `m = k`. -/
def JustIdentified {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : GMMMomentModel W Ω μ) : Prop :=
  M.m = M.k

/-- The model is overidentified when `m > k`. -/
def Overidentified {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : GMMMomentModel W Ω μ) : Prop :=
  M.k < M.m

/-- The sample moment vector `ḡₙ(θ) = (1/n) ∑ᵢ g(Wᵢ, θ)`. -/
noncomputable def gmmSampleMoment {W : Type*} [MeasurableSpace W] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : GMMMomentModel W Ω μ) (n : ℕ) (θ : Fin M.k → ℝ) (ω : Ω) : Fin M.m → ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M.g (M.Wobs i ω) θ

/-- The GMM quadratic criterion `Q̂ₙ(θ) = ḡₙ(θ)ᵀ Ŵₙ ḡₙ(θ)`. -/
noncomputable def gmmCriterion {W : Type*} [MeasurableSpace W] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : GMMMomentModel W Ω μ) (n : ℕ) (θ : Fin M.k → ℝ) (ω : Ω) : ℝ :=
  dotProduct (gmmSampleMoment M n θ ω)
    (Matrix.mulVec (M.wHat n ω) (gmmSampleMoment M n θ ω))

/-- A parameter `θ` is a GMM estimator at sample size `n` and outcome `ω` when
`θ ∈ Θ` and it minimizes the quadratic criterion over `Θ`. The page defines the
estimator as a minimizer and does not claim one always exists. -/
def IsGMMEstimator {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : GMMMomentModel W Ω μ) (n : ℕ) (ω : Ω) (θ : Fin M.k → ℝ) : Prop :=
  θ ∈ M.Theta ∧ IsMinOn (fun θ => gmmCriterion M n θ ω) M.Theta θ

/-- **The generalized method of moments (GMM) model and estimator.**
A GMM moment model identifies a finite-dimensional parameter `θ₀ ∈ Θ ⊆ ℝᵏ` through
`m ≥ k` population moment restrictions `𝔼[g(Wᵢ, θ₀)] = 0`, estimated by minimizing a
quadratic form in the sample moments. The observations are formalized as a stationary
ergodic sequence `Wobs i = X ∘ T^[i]` with `T` measure-preserving and ergodic for `μ`
(the page's stationary ergodic setting; i.i.d. is the special case of the shift on
path space with product measure); `g` is totalized to all of `ℝᵏ` with joint
measurability on `𝓦 × Θ`, integrability and identification imposed on `Θ`; Bochner
integrals and `1 ≤ n` supply the page's implicit integrability and sample-size
conditions; convergence in probability on the probability space is convergence in
measure, stated entrywise since finite dimensionality makes entrywise and norm
convergence coincide.

A parameter is a GMM estimator (`IsGMMEstimator`) when it lies in `Θ` and minimizes
the quadratic criterion `Q̂ₙ(θ) = ḡₙ(θ)ᵀ Ŵₙ ḡₙ(θ)` over `θ ∈ Θ`; the page defines the
estimator as a minimizer and does not claim one always exists, so the construction
takes an explicit existence hypothesis `hex`.

Sources: Lars Peter Hansen, "Large Sample Properties of Generalized Method of
Moments Estimators", Econometrica 50(4):1029–1054, 1982,
doi:10.2307/1912775, Section 2 (pp. 1030–1034); Whitney K. Newey and Daniel
McFadden, "Chapter 36: Large sample estimation and hypothesis testing", Handbook
of Econometrics, Vol. 4, Elsevier, 1994, pp. 2111–2245,
doi:10.1016/S1573-4412(05)80005-4, Section 1.2 (pp. 2116–2118). -/
def_wanted gmmEstimator {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : GMMMomentModel W Ω μ) (n : ℕ)
    (hn : 1 ≤ n) (ω : Ω) (hex : ∃ θ, IsGMMEstimator M n ω θ) :
    { θ : Fin M.k → ℝ // IsGMMEstimator M n ω θ }

end MathlibExt.Economics.GeneralizedMethodOfMomentsWanted
