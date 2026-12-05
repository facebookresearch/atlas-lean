/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.EMBayesianLassoWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

/-- Observation covariance at the current residual and locus variances. -/
def observationCovariance {n p : ℕ} {m : Fin p → ℕ}
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (s : ℝ) (t : Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ k, t k • (Z k * (Z k)ᵀ)) + s • 1

/-- Generalized least-squares fixed effects for a given observation covariance. -/
noncomputable def fixedEffects {n q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin q) :=
  toEuclideanLin ((Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹) y

/-- Conditional mean of a locus effect at the current fixed effects and variances. -/
noncomputable def locusMean {n q d : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : Matrix (Fin n) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin q))
    (V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  toEuclideanLin (t • (Zᵀ * V⁻¹)) (y - toEuclideanLin X β)

/-- Conditional covariance of a locus effect. -/
noncomputable def locusCovariance {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  t • 1 - t ^ 2 • (Zᵀ * V⁻¹ * Z)

/-- Conditional squared-effect moment, expressed through mean and covariance. -/
def squaredEffect {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i, (a i) ^ 2) + C.trace

/-- The residual-variance update displayed in the EM-Bayesian LASSO algorithm. -/
noncomputable def residualVariance {n q p : ℕ} {m : Fin p → ℕ}
    (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (β : EuclideanSpace ℝ (Fin q))
    (a : (k : Fin p) → EuclideanSpace ℝ (Fin (m k)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) *
    ((y - toEuclideanLin X β).ofLp ⬝ᵥ
      (y - toEuclideanLin X β - ∑ k, toEuclideanLin (Z k) (a k)).ofLp)

/-- Loci retained after dropping exactly the zero estimated effect vectors. -/
def retainedLoci {p : ℕ} {m : Fin p → ℕ}
    (a : (k : Fin p) → EuclideanSpace ℝ (Fin (m k))) : Set (Fin p) :=
  {k | a k ≠ 0}

/-- Complete-data locus log-posterior, omitting the constant independent of `v`. -/
noncomputable def locusLogPosterior {d : ℕ} (logPrior : ℝ → ℝ) (v : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(d : ℝ) / 2 * Real.log v - (∑ i, (g i) ^ 2) / (2 * v) + logPrior v

/-- Positive locus-variance M-step maximizers for the chosen hyperprior and second moment.
The set-valued update does not assume that an arbitrary hyperprior has a unique maximizer. -/
noncomputable def varianceMaximizers (d : ℕ) (logPrior : ℝ → ℝ) (S : ℝ) : Set ℝ :=
  {v | 0 < v ∧ IsMaxOn
    (fun w => -(d : ℝ) / 2 * Real.log w - S / (2 * w) + logPrior w) (Set.Ioi 0) v}

/-- One plug-in update: GLS fixed effects, residual variance, locus-variance maximizers,
and retained loci, using the newly computed fixed effects in the E-step formulas. -/
noncomputable def emUpdate {n q p : ℕ} {m : Fin p → ℕ}
    (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (s : ℝ) (t : Fin p → ℝ) (logPrior : Fin p → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin q) × ℝ × ((k : Fin p) → Set ℝ) × Set (Fin p) :=
  let V := observationCovariance Z s t
  let b := fixedEffects X V y
  let a := fun k => locusMean X (Z k) b V (t k) y
  let C := fun k => locusCovariance (Z k) V (t k)
  (b, residualVariance X Z b a y,
    (fun k => varianceMaximizers (m k) (logPrior k) (squaredEffect (a k) (C k))),
    retainedLoci a)

/-- **One EM-Bayesian LASSO step for the multi-locus mixed model.** Conditional on the
current variance components, mutually independent Gaussian locus effects and independent
Gaussian noise give observation covariance `V`, the GLS fixed-effect estimate, and the
Gaussian posterior locus means, covariances and squared-effect moments. The displayed
residual update uses these posterior means, and zero posterior mean vectors are dropped.
Each locus-variance M-step maximizes the expected
complete-data log-posterior, which depends on the posterior only through its second moment.

The hyperprior is supplied by a measurable finite log-density on positive variances, whose
exponential integrates to one. This leaves its lasso-inducing choice explicit rather than
asserting a universal closed-form update. `varianceMaximizers` specifies the M-step whenever
such a positive maximizer is chosen. Finite positive observation and locus dimensions,
positive current variances, and nonsingular covariance and GLS normal matrices are the
regularity conditions for these inverse formulas. Conditional-law and moment identities
hold almost everywhere in the observation law. They use a fixed current `β`; `emUpdate`
records the algorithm's plug-in use of the GLS estimate in these formulas.
Gaussian conditioning is provided by `MetaMathlibExt.condDistrib_multivariateGaussian`.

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
    (hprior : ∀ k, Measurable (logPrior k))
    (hpriorMass : ∀ k, ∫ v in Set.Ioi (0 : ℝ), Real.exp (logPrior k v) = 1)
    (hV : IsUnit (observationCovariance Z s t).det)
    (hX : IsUnit (Xᵀ * (observationCovariance Z s t)⁻¹ * X).det) :
    let V := observationCovariance Z s t
    let Y : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω => toEuclideanLin X β + (∑ k, toEuclideanLin (Z k) (γ k ω)) + ε ω
    let a := fun k y => locusMean X (Z k) β V (t k) y
    let C := fun k => locusCovariance (Z k) V (t k)
    P.map Y = multivariateGaussian (toEuclideanLin X β) V ∧
      (∀ y, IsMinOn
        (fun b => (y - toEuclideanLin X b).ofLp ⬝ᵥ
          V⁻¹ *ᵥ (y - toEuclideanLin X b).ofLp)
        Set.univ (fixedEffects X V y)) ∧
      (∀ᵐ y ∂P.map Y,
        (∀ k,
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
                (Set.Ioi 0) v)) ∧
        residualVariance X Z β (fun k => a k y) y =
          (1 / (n : ℝ)) *
            ((y - toEuclideanLin X β).ofLp ⬝ᵥ
              (y - toEuclideanLin X β - ∑ k, toEuclideanLin (Z k)
                (∫ g, g ∂condDistrib (γ k) Y P y)).ofLp) ∧
        (∀ k, k ∈ retainedLoci (fun j => a j y) ↔
          (∫ g, g ∂condDistrib (γ k) Y P y) ≠ 0))

end WantedExt.Biology.StatisticalGenetics.EMBayesianLassoWanted
