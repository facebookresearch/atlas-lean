/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares
public import MathlibExt.Probability.Statistics.MixedModelEquations
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.EMBayesianLassoWanted

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open scoped BigOperators

/-- `locusMean X Z β V t y = t Zᵀ V⁻¹ (y − X β)`. When `V` is the observation covariance
`∑ₖ tₖ Zₖ Zₖᵀ + s I`, it is the conditional mean given `Y = y` of a locus effect with incidence
matrix `Z` and prior `N(0, t I)`. -/
noncomputable def locusMean {n q d : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : Matrix (Fin n) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin q))
    (V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  toEuclideanLin (t • (Zᵀ * V⁻¹)) (y - toEuclideanLin X β)

/-- `locusCovariance Z V t = t I − t² Zᵀ V⁻¹ Z`. When `V` is the observation covariance, it is
the conditional covariance given `Y` of a locus effect with incidence matrix `Z` and prior
`N(0, t I)`. -/
noncomputable def locusCovariance {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  t • 1 - t ^ 2 • (Zᵀ * V⁻¹ * Z)

/-- `squaredEffect a C = ∑ᵢ aᵢ² + tr C`, the second moment `E(γᵀγ)` of a random vector `γ` with
mean `a` and covariance `C`. -/
def squaredEffect {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i, (a i) ^ 2) + C.trace

/-- The residual-variance update `σ̂² = (1/n) (y − Xβ)ᵀ [(y − Xβ) − ∑ₖ Zₖ aₖ]` of the
EM-Bayesian LASSO algorithm, for observations `y`, fixed effects `β` and locus effect
estimates `aₖ`. -/
noncomputable def residualVariance {n q p : ℕ} {m : Fin p → ℕ}
    (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (β : EuclideanSpace ℝ (Fin q))
    (a : (k : Fin p) → EuclideanSpace ℝ (Fin (m k)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) *
    ((y - toEuclideanLin X β).ofLp ⬝ᵥ
      (y - toEuclideanLin X β - ∑ k, toEuclideanLin (Z k) (a k)).ofLp)

/-- `−(d/2) log v − (∑ᵢ gᵢ²)/(2v) + logPrior v`: the complete-data log-posterior of the
variance `v` of a `d`-dimensional locus effect `g` with prior `N(0, v I)` and log hyperprior
density `logPrior`, up to a constant independent of `v`. -/
noncomputable def locusLogPosterior {d : ℕ} (logPrior : ℝ → ℝ) (v : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(d : ℝ) / 2 * Real.log v - (∑ i, (g i) ^ 2) / (2 * v) + logPrior v

/-- The maximizers `v > 0` on `(0, ∞)` of `w ↦ −(d/2) log w − S/(2w) + logPrior w`: the M-step
for the variance of a `d`-dimensional locus effect with second moment `S` and log hyperprior
density `logPrior`. The set may be empty or have several elements. -/
noncomputable def varianceMaximizers (d : ℕ) (logPrior : ℝ → ℝ) (S : ℝ) : Set ℝ :=
  {v | 0 < v ∧ IsMaxOn
    (fun w => -(d : ℝ) / 2 * Real.log w - S / (2 * w) + logPrior w) (Set.Ioi 0) v}

/-- One plug-in EM update at residual variance `s` and locus variances `tₖ`. With
`V = ∑ₖ tₖ Zₖ Zₖᵀ + s I`, it returns the GLS fixed effects `b = (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ y`, the
residual variance `(1/n) (y − Xb)ᵀ [(y − Xb) − ∑ₖ Zₖ aₖ]` with `aₖ = tₖ Zₖᵀ V⁻¹ (y − Xb)`, and
for each locus the M-step maximizers for the second moment `∑ᵢ aₖᵢ² + tr Cₖ` with
`Cₖ = tₖ I − tₖ² Zₖᵀ V⁻¹ Zₖ`. -/
noncomputable def emUpdate {n q p : ℕ} {m : Fin p → ℕ}
    (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (s : ℝ) (t : Fin p → ℝ) (logPrior : Fin p → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin q) × ℝ × ((k : Fin p) → Set ℝ) :=
  let V := phenCov (Matrix.of fun i (j : Σ k, Fin (m k)) => Z j.1 i j.2)
    (Matrix.blockDiagonal' fun k => t k • (1 : Matrix (Fin (m k)) (Fin (m k)) ℝ)) (s • 1)
  let b := toEuclideanLin (glsMatrix X V) y
  let a := fun k => locusMean X (Z k) b V (t k) y
  let C := fun k => locusCovariance (Z k) V (t k)
  (b, residualVariance X Z b a y,
    (fun k => varianceMaximizers (m k) (logPrior k) (squaredEffect (a k) (C k))))

/-- **One EM-Bayesian LASSO step for the multi-locus mixed model.** Conditional on the
current variance components, mutually independent Gaussian locus effects and independent
Gaussian noise give observation covariance `V`, the GLS fixed-effect estimate, and the
Gaussian posterior locus means, covariances and squared-effect moments. Each locus-variance
M-step maximizes the expected complete-data log-posterior, which depends on the posterior only
through its second moment.

Each `logPrior k` is the log of a hyperprior density on positive variances; it need not be
normalizable (for example Jeffreys' `-Real.log v`). This leaves its lasso-inducing choice
explicit rather than asserting a universal closed-form update. `varianceMaximizers` specifies
the M-step whenever such a positive maximizer is chosen. Finite positive observation and locus
dimensions, positive current variances, and a nonsingular GLS normal matrix are the regularity
conditions for these formulas. Conditional-law and moment identities hold almost everywhere in
the observation law. They use a fixed current `β`; `emUpdate` records the algorithm's plug-in
use of the GLS estimate in these formulas.

`V` is `phenCov Z' G (s • 1)` for the incidence matrices `Zₖ` side by side as `Z'` and the
block-diagonal `G = diag(tₖ I)`, and the fixed effects are `glsMatrix X V`. For this stacked
model the marginal law is
`MathlibExt.Biology.StatisticalGenetics.MixedModel.map_mixedModel_response`, and the
conditional law of `γₖ` is the `k`-th block of
`MathlibExt.Biology.StatisticalGenetics.MixedModel.condDistrib_mixedModel`; Gaussian conditioning
is `MetaMathlibExt.condDistrib_multivariateGaussian`.

Sources: C. L. Tamba, Y. L. Ni and Y. M. Zhang, "Iterative sure independence screening
EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies", PLoS
Computational Biology (2017), Methods, "EM-Bayesian LASSO (EM-BLASSO)", equations (5)–(7),
https://doi.org/10.1371/journal.pcbi.1005357; S. Xu, "An expectation-maximization algorithm
for the Lasso estimation of quantitative trait locus effects", Heredity 105 (2010),
483–494, https://doi.org/10.1038/hdy.2009.180. -/
public theorem_wanted em_step {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n q p : ℕ) (m : Fin p → ℕ)
    (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (β : EuclideanSpace ℝ (Fin q)) (s : ℝ) (t : Fin p → ℝ)
    (γ : (k : Fin p) → Ω → EuclideanSpace ℝ (Fin (m k)))
    (ε : Ω → EuclideanSpace ℝ (Fin n))
    (logPrior : Fin p → ℝ → ℝ)
    (hn : 0 < n) (hm : ∀ k, 0 < m k) (hs : 0 < s) (ht : ∀ k, 0 < t k)
    (hγ : ∀ k, Measurable (γ k)) (hε : Measurable ε)
    (hγind : iIndepFun γ P)
    (hnoise : IndepFun (fun ω => fun k => γ k ω) ε P)
    (hγlaw : ∀ k, P.map (γ k) = multivariateGaussian 0 (t k • 1))
    (hεlaw : P.map ε = multivariateGaussian 0 (s • 1))
    (hX : IsUnit (Xᵀ * (phenCov (Matrix.of fun i (j : Σ k, Fin (m k)) => Z j.1 i j.2)
      (Matrix.blockDiagonal' fun k => t k • (1 : Matrix (Fin (m k)) (Fin (m k)) ℝ))
      (s • 1))⁻¹ * X).det) :
    let V := phenCov (Matrix.of fun i (j : Σ k, Fin (m k)) => Z j.1 i j.2)
      (Matrix.blockDiagonal' fun k => t k • (1 : Matrix (Fin (m k)) (Fin (m k)) ℝ)) (s • 1)
    let Y : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω => toEuclideanLin X β + (∑ k, toEuclideanLin (Z k) (γ k ω)) + ε ω
    let a := fun k y => locusMean X (Z k) β V (t k) y
    let C := fun k => locusCovariance (Z k) V (t k)
    P.map Y = multivariateGaussian (toEuclideanLin X β) V ∧
      (∀ y, IsMinOn
        (fun b => (y - toEuclideanLin X b).ofLp ⬝ᵥ
          V⁻¹ *ᵥ (y - toEuclideanLin X b).ofLp)
        Set.univ (toEuclideanLin (glsMatrix X V) y)) ∧
      (∀ᵐ y ∂P.map Y,
        ∀ k,
          let ν := condDistrib (γ k) Y P y
          ν = multivariateGaussian (a k y) (C k) ∧
            (∫ g, g ∂ν) = a k y ∧
            (∀ i j, covariance (fun g => g i) (fun g => g j) ν = C k i j) ∧
            (∫ g, ∑ i, (g i) ^ 2 ∂ν) = squaredEffect (a k y) (C k) ∧
            (∀ v, 0 < v →
              (∫ g, locusLogPosterior (logPrior k) v g ∂ν) =
                -(m k : ℝ) / 2 * Real.log v -
                  squaredEffect (a k y) (C k) / (2 * v) + logPrior k v) ∧
            (∀ v, v ∈ varianceMaximizers (m k) (logPrior k)
                (squaredEffect (a k y) (C k)) ↔
              0 < v ∧ IsMaxOn
                (fun w => ∫ g, locusLogPosterior (logPrior k) w g ∂ν)
                (Set.Ioi 0) v))

end WantedExt.Biology.StatisticalGenetics.EMBayesianLassoWanted
