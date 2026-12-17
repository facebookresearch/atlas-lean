/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.LogLinearMicrobiomeAssociationWanted

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Probability.Statistics.MultipleTesting

/-- Total-sum relative abundance. -/
noncomputable def relativeAbundance (p n : ℕ) (c : Fin p → Fin n → ℝ) :
    Fin p → Fin n → ℝ := fun f s => c f s / ∑ g, c g s

/-- Half the smallest positive relative abundance; zero for a feature with no positives. -/
noncomputable def pseudocount (p n : ℕ) (c : Fin p → Fin n → ℝ) (f : Fin p) : ℝ := by
  classical
  let positives := (Finset.univ.image (relativeAbundance p n c f)).filter (0 < ·)
  exact if h : positives.Nonempty then positives.min' h / 2 else 0

/-- Feature-specific pseudocount log transform. -/
noncomputable def logAbundance (p n : ℕ) (c : Fin p → Fin n → ℝ) :
    Fin p → Fin n → ℝ := fun f s =>
  Real.log (relativeAbundance p n c f s + pseudocount p n c f)

/-- Fixed-effect design, with `none` indexing the intercept. -/
def fixedDesign (n q : ℕ) (x : Fin n → Fin q → ℝ) : Matrix (Fin n) (Option (Fin q)) ℝ :=
  fun s k => match k with | none => 1 | some k => x s k

/-- Subject covariance and residual variance to be fitted separately for each feature. -/
structure VarianceComponents (r : ℕ) where
  subjectCovariance : Matrix (Fin r) (Fin r) ℝ
  residualVariance : ℝ

/-- The response covariance for variance components $(G, \sigma^2)$: entry $(s, t)$ is
$z_s^\top G z_t$ if samples $s$ and $t$ share a subject and some subject has two samples (and $0$
otherwise), plus $\sigma^2$ if $s = t$. -/
noncomputable def responseCovariance (n j r : ℕ) (subject : Fin n → Fin j)
    (z : Fin n → Fin r → ℝ) (θ : VarianceComponents r) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun s t =>
    (if Function.Injective subject then 0 else
      if subject s = subject t then ∑ a, ∑ b, z s a * θ.subjectCovariance a b * z t b
      else 0) + if s = t then θ.residualVariance else 0

/-- GLS coefficient estimates for specified variance components. -/
noncomputable def fittedCoefficients (n j q r : ℕ) (subject : Fin n → Fin j)
    (x : Fin n → Fin q → ℝ) (z : Fin n → Fin r → ℝ)
    (θ : VarianceComponents r) (y : Fin n → ℝ) : Option (Fin q) → ℝ :=
  glsMatrix (fixedDesign n q x) (responseCovariance n j r subject z θ) *ᵥ y

/-- Model-based covariance of the GLS fixed-effect estimates. -/
noncomputable def coefficientCovariance (n j q r : ℕ) (subject : Fin n → Fin j)
    (x : Fin n → Fin q → ℝ) (z : Fin n → Fin r → ℝ)
    (θ : VarianceComponents r) : Matrix (Option (Fin q)) (Option (Fin q)) ℝ :=
  ((fixedDesign n q x)ᵀ * (responseCovariance n j r subject z θ)⁻¹ * fixedDesign n q x)⁻¹

/-- The restricted deviance $\log \det V + \log \det (X^\top V^{-1} X) + e^\top V^{-1} e$, where $V$
is the response covariance, $X$ the fixed-effect design and $e = y - X \hat\beta$ the GLS residual,
with Lean's conventions $\log x = \log |x|$ (so $\log 0 = 0$) and $A^{-1} = 0$ for a singular
matrix $A$. For positive definite $V$ and $X^\top V^{-1} X$ it is twice the negative restricted
Gaussian log likelihood up to a constant independent of the variance components. -/
noncomputable def restrictedDeviance (n j q r : ℕ) (subject : Fin n → Fin j)
    (x : Fin n → Fin q → ℝ) (z : Fin n → Fin r → ℝ)
    (y : Fin n → ℝ) (θ : VarianceComponents r) : ℝ :=
  let X := fixedDesign n q x
  let V := responseCovariance n j r subject z θ
  let e := y - X *ᵥ fittedCoefficients n j q r subject x z θ y
  Real.log V.det + Real.log (Xᵀ * V⁻¹ * X).det + e ⬝ᵥ (V⁻¹ *ᵥ e)

/-- A REML fit: variance components $(G, \sigma^2)$ with $G$ positive semidefinite, $\sigma^2 > 0$,
and the response covariance $V$ and $X^\top V^{-1} X$ positive definite, that minimize the
restricted deviance among all such components. This predicate does not assert that an optimizer
exists for every response. -/
noncomputable def IsREMLFit (n j q r : ℕ) (subject : Fin n → Fin j)
    (x : Fin n → Fin q → ℝ) (z : Fin n → Fin r → ℝ)
    (y : Fin n → ℝ) (θ : VarianceComponents r) : Prop :=
  let admissible := fun η : VarianceComponents r =>
    η.subjectCovariance.PosSemidef ∧ 0 < η.residualVariance ∧
      (responseCovariance n j r subject z η).PosDef ∧
      ((fixedDesign n q x)ᵀ * (responseCovariance n j r subject z η)⁻¹ *
        fixedDesign n q x).PosDef
  admissible θ ∧ IsMinOn (restrictedDeviance n j q r subject x z y) {η | admissible η} θ

/-- Studentized fitted coefficient for testing the zero-coefficient null. -/
noncomputable def coefficientStatistic (n j q r : ℕ) (subject : Fin n → Fin j)
    (x : Fin n → Fin q → ℝ) (z : Fin n → Fin r → ℝ)
    (θ : VarianceComponents r) (y : Fin n → ℝ) (k : Fin q) : ℝ :=
  fittedCoefficients n j q r subject x z θ y (some k) /
    Real.sqrt (coefficientCovariance n j q r subject x z θ (some k) (some k))

open Classical in
/-- The log-linear per-feature association workflow of Mallick et al. Preprocessing uses
positive sample totals and retained features having a positive observation, so the minimum
positive relative abundance and its logarithm are defined. The response is an observed
realization of the Gaussian subject model; the Gaussian assumption is on the modeled response,
rather than on all possible normalized count tables.

Fitting is conditional on an identifiable positive-variance REML fit at the observation and
almost surely under the model. Coefficients are GLS estimates under those fitted components;
without repeated measures they minimize the ordinary residual sum of squares. A nominal test
uses the two-sided tail of a reference law for this fitted studentized coefficient under its
zero-coefficient null. The null-law hypothesis records the calibration required of that test,
without prescribing degrees of freedom absent from the statement of the workflow.

All feature-coefficient pairs enter one BH adjustment. Its non-strict rejection thresholds
characterize the adjusted values at every level; reporting uses a strict cutoff. The level
`1 / 4` gives the source's multi-omics reporting choice. No independence across features or
p-values, and no universal FDR bound, is asserted.

H. Mallick, A. Rahnavard, L. J. McIver, et al., "Multivariable association discovery in
population-scale meta-omics studies", PLoS Computational Biology 17 (2021), e1009442,
Design and implementation and Fig. 5, https://doi.org/10.1371/journal.pcbi.1009442. -/
public theorem_wanted logLinearAssociation
    (p n j q r : ℕ) (c : Fin p → Fin n → ℝ)
    (subject : Fin n → Fin j) (x : Fin n → Fin q → ℝ) (z : Fin n → Fin r → ℝ)
    (hcounts : ∀ f s, 0 ≤ c f s) (htotals : ∀ s, 0 < ∑ f, c f s)
    (hretained : ∀ f, ∃ s, 0 < c f s)
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Fin p → Option (Fin q) → ℝ) (G : Fin p → Matrix (Fin r) (Fin r) ℝ)
    (σ₂ : Fin p → ℝ≥0) (hG : ¬ Function.Injective subject → ∀ f, (G f).PosSemidef)
    (b : Fin p → Fin j → Ω → EuclideanSpace ℝ (Fin r))
    (ε : Fin p → Ω → EuclideanSpace ℝ (Fin n)) (Y : Fin p → Ω → Fin n → ℝ)
    (hb : ¬ Function.Injective subject → ∀ f t, HasLaw (b f t) (multivariateGaussian 0 (G f)) μ)
    (hε : ∀ f, HasLaw (ε f) (multivariateGaussian 0
      ((σ₂ f : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (hsubjects : ¬ Function.Injective subject → ∀ f, iIndepFun (b f) μ)
    (hnoise : ¬ Function.Injective subject → ∀ f, IndepFun (fun ω t => b f t ω) (ε f) μ)
    (hmodel : ∀ f ω s, Y f ω s = β f none + (∑ k, x s k * β f (some k)) +
      (if Function.Injective subject then 0 else ∑ a, z s a * b f (subject s) ω a) + ε f ω s)
    (ω₀ : Ω) (hobserved : ∀ f s, Y f ω₀ s = logAbundance p n c f s)
    (fit : Fin p → (Fin n → ℝ) → VarianceComponents r)
    (hfit : ∀ f, IsREMLFit n j q r subject x z (logAbundance p n c f)
        (fit f (logAbundance p n c f)) ∧
      ∀ᵐ ω ∂μ, IsREMLFit n j q r subject x z (Y f ω) (fit f (Y f ω)))
    (reference : Fin p → Fin q → Measure ℝ)
    (hrefprob : ∀ f k, IsProbabilityMeasure (reference f k))
    (hnull : ∀ f k, β f (some k) = 0 → HasLaw
      (fun ω => coefficientStatistic n j q r subject x z (fit f (Y f ω)) (Y f ω) k)
      (reference f k) μ)
    (level : ℝ) (hlevel : level ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (a : Fin p → Fin n → ℝ) (δ : Fin p → ℝ) (y : Fin p → Fin n → ℝ)
      (βhat : Fin p → Option (Fin q) → ℝ) (se nominal adjusted : Fin p → Fin q → ℝ)
      (reported : Finset (Fin p × Fin q)),
      (∀ f s, a f s = c f s / ∑ g, c g s) ∧
      (∀ f, 0 < δ f ∧ (∃ s, a f s = 2 * δ f) ∧
        ∀ s, 0 < a f s → 2 * δ f ≤ a f s) ∧
      (∀ f s, y f s = Real.log (a f s + δ f) ∧ y f s = Y f ω₀ s) ∧
      (∀ f, HasLaw (fun ω => WithLp.toLp 2 (Y f ω))
        (multivariateGaussian (WithLp.toLp 2 ((fixedDesign n q x) *ᵥ β f))
          (responseCovariance n j r subject z ⟨G f, σ₂ f⟩)) μ) ∧
      (∀ f, IsREMLFit n j q r subject x z (y f) (fit f (y f)) ∧
        βhat f = fittedCoefficients n j q r subject x z (fit f (y f)) (y f)) ∧
      (Function.Injective subject → ∀ f,
        IsMinOn (fun v : Option (Fin q) → ℝ =>
          ∑ s, (y f s - (fixedDesign n q x *ᵥ v) s) ^ 2) Set.univ (βhat f)) ∧
      (∀ f k, 0 < se f k ∧ se f k =
        Real.sqrt (coefficientCovariance n j q r subject x z (fit f (y f)) (some k) (some k))) ∧
      (∀ f k, nominal f k = (reference f k).real {t | |βhat f (some k) / se f k| ≤ |t|} ∧
        nominal f k ∈ Set.Icc (0 : ℝ) 1 ∧
        (β f (some k) = 0 → IsValidPValue μ (fun ω => (reference f k).real
          {t | |coefficientStatistic n j q r subject x z (fit f (Y f ω)) (Y f ω) k| ≤ |t|}))) ∧
      (∀ f k, adjusted f k ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1,
        (finProdFinEquiv (f, k) ∈ bhRejections α
          (fun i => nominal (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ↔
          adjusted f k ≤ α)) ∧
      (∀ f k, (f, k) ∈ reported ↔ adjusted f k < level)

end WantedExt.Biology.LogLinearMicrobiomeAssociationWanted
