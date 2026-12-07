/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Balance
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Order.Filter.Extr
public import Mathlib.Basic.NNReal.Defs

/-! # Iterative sure independence screening with the SCAD penalty -/

@[expose] public section

namespace WantedExt.Biology.IterativeSureIndependenceScreeningSCADWanted

open MeasureTheory ProbabilityTheory

/-- The additive genetic model for a trait after correction for fixed covariates. -/
structure GeneticModel (n p : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  mean : ℝ
  effect : Fin p → ℝ
  sigma : NNReal
  noise : Ω → EuclideanSpace ℝ (Fin n)
  noise_law : HasLaw noise
    (multivariateGaussian 0 ((sigma : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P

/-- The trait `μ + ∑ᵢ Xᵢ βᵢ + ε` at one observation of the noise vector. -/
noncomputable def phenotype {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : GeneticModel n p Ω P) (X : Matrix (Fin n) (Fin p) ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => M.mean + ∑ j, X k j * M.effect j + M.noise ω k)

/-- Ordinary-least-squares residualization against a finite-dimensional covariate space. -/
noncomputable def olsResidual {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y - C.starProjection y

/-- Sample standard deviation, with the sum of squared deviations divided by `n − 1`. -/
noncomputable def sampleDeviation {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ k, (Fintype.balance x k) ^ 2) / ((n : ℝ) - 1))

/-- Center and scale each genotype column separately by its sample standard deviation. -/
noncomputable def standardizedGenotypes {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  fun k j => Fintype.balance (fun i => X i j) k / sampleDeviation (fun i => X i j)

/-- Smoothly clipped absolute deviation, evaluated only at nonnegative magnitudes. -/
noncomputable def scadPenalty (lam gamma : ℝ) (t : NNReal) : ℝ :=
  if (t : ℝ) ≤ lam then lam * t
  else if (t : ℝ) ≤ gamma * lam then
    (gamma * lam * t - ((t : ℝ) ^ 2 + lam ^ 2) / 2) / (gamma - 1)
  else lam ^ 2 * (gamma + 1) / 2

/-- Coefficients are zero outside the screened set. -/
def SupportedOn {p : ℕ} (s : Finset (Fin p)) (β : Fin p → ℝ) : Prop :=
  Function.support β ⊆ (s : Set (Fin p))

/-- Residual sum of squares plus the SCAD penalties for the screened coefficients. -/
noncomputable def scadObjective {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (lam gamma : ℝ) (s : Finset (Fin p))
    (β : Fin p → ℝ) : ℝ :=
  (∑ k, (r k - ∑ j ∈ s, Z k j * β j) ^ 2) +
    ∑ j ∈ s, scadPenalty lam gamma ⟨|β j|, abs_nonneg (β j)⟩

/-- The intercept and the standardized genotype vectors of the already selected SNPs. -/
noncomputable def conditioningSpace {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ
    ({WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))} ∪
      Set.range (fun j : s => WithLp.toLp 2 (fun k => Z k j)))

/-- Screen unselected SNPs by marginal Pearson correlation of their original standardized
columns with the current residual response. Positive variances exclude undefined correlations. -/
noncomputable def screen {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (significant : Finset (Fin p) → ℝ → Prop)
    (s : Finset (Fin p)) : Finset (Fin p) := by
  classical
  let ν := uniformOn (Set.univ : Set (Fin n))
  exact Finset.univ.filter fun j =>
    j ∉ s ∧ 0 < Var[fun k => Z k j; ν] ∧ 0 < Var[fun k => r k; ν] ∧
      significant s
        (cov[fun k => Z k j, fun k => r k; ν] /
          (Real.sqrt Var[fun k => Z k j; ν] * Real.sqrt Var[fun k => r k; ν]))

/-- Fixed-effect design containing the intercept and the supplied covariate columns. -/
def fixedEffectDesign {n q : ℕ} (C : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin n) (Unit ⊕ Fin q) ℝ :=
  fun k j => Sum.elim (fun _ => 1) (fun i => C k i) j

open Classical in
/-- A finite residual-screening-and-SCAD run followed by multi-locus mixed-model estimation
and testing on the original trait, fixed-effect design, and union-restricted original genotypes.
The estimator's fitting and testing rules are supplied through its interface. -/
structure ScreeningRun {n p q : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ)
    (y rawTrait : EuclideanSpace ℝ (Fin n)) (C : Matrix (Fin n) (Fin q) ℝ)
    (lam gamma : ℝ) (significant : Finset (Fin p) → ℝ → Prop) (rounds : ℕ)
    (mixedModelEstimator : (s : Finset (Fin p)) → Matrix (Fin n) s ℝ →
      Matrix (Fin n) (Unit ⊕ Fin q) ℝ → EuclideanSpace ℝ (Fin n) →
      (s → ℝ) × (s → ℝ)) where
  selected : Fin (rounds + 1) → Finset (Fin p)
  coefficient : Fin rounds → Fin p → ℝ
  initial : selected 0 = ∅
  step : ∀ k : Fin rounds,
    let s := selected k.castSucc
    let r := olsResidual (conditioningSpace Z s) y
    let candidates := screen Z r significant s
    SupportedOn candidates (coefficient k) ∧
      IsMinOn (scadObjective Z r lam gamma candidates) {β | SupportedOn candidates β}
        (coefficient k) ∧
      selected k.succ = s ∪ candidates.filter (fun j => coefficient k j ≠ 0)
  unionSelected : Finset (Fin p)
  union_eq : unionSelected = Finset.univ.biUnion selected
  result : (unionSelected → ℝ) × (unionSelected → ℝ)
  result_eq : result = mixedModelEstimator unionSelected (fun k j => X k j)
    (fixedEffectDesign C) rawTrait

/-- Construct iterative sure independence screening with SCAD for an OLS-corrected trait
following `y = μ + ∑ᵢ Xᵢ βᵢ + ε`, with `ε ∼ MVNₙ(0, σ² I)`.

The source states: "We center each input variables so that the observed mean is 0, and scale
each predictor so that the sample standard deviation is 1." Each genotype column is therefore
centered and scaled separately, using divisor `n − 1`, and the corrected response is centered
before the no-intercept SCAD objective. At least two observations and positive sample deviations
of the input columns supply the conditions needed for this convention.

Following the source's ISIS paragraph, regress the response on the selected SNPs and use
"the residuals as the new response" for marginal screening and SCAD on the remaining variables.
Each round correlates original standardized candidate columns with the response residual,
fits that residual on only newly screened candidates, and adds their nonzero coefficients.
This gives the source's `T₁ ∪ T₂` construction and its cumulative iteration. Every unselected
SNP is reconsidered, allowing jointly relevant SNPs to enter in later rounds.

The SCAD parameters satisfy `λ > 0` and `γ > 2`; its input is `|βⱼ| ≥ 0` and its three
branches are `λt`, `(γλt − (t² + λ²)/2)/(γ − 1)`, and `λ²(γ + 1)/2`, with boundaries
`t ≤ λ`, `λ < t ≤ γλ`, and `γλ < t`, respectively. The significance predicate and positive
number of rounds are supplied rather than fixing a threshold or stopping rule. Screening
excludes zero-variance responses or predictors. The qualitative setting `p ≫ n` is weakened
to `n < p`; no screening probability or oracle-property guarantee is asserted.

The original trait, an explicit intercept-plus-covariate design spanning the fixed covariates,
and the original genotype matrix restricted to the selected union are passed to the supplied
multi-locus mixed-model estimator for effect estimation and testing.

Sources: C. L. Tamba, Y. L. Ni and Y. M. Zhang, "Iterative sure independence screening
EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies", PLoS
Computational Biology (2017), Methods, "Genetic model", "SCAD", equations (1)–(4), and
"Iterative Sure Independence Screening-EM Bayesian LASSO", including the estimation model (10),
https://doi.org/10.1371/journal.pcbi.1005357; J. Fan and R. Li, "Variable selection via
nonconcave penalized likelihood and its oracle properties", Journal of the American
Statistical Association 96 (2001), 1348–1360, https://doi.org/10.1198/016214501753382273. -/
public def_wanted iterativeSureIndependenceScreeningSCAD (n p : ℕ) (hn : 2 ≤ n)
    (hp : n < p) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : GeneticModel n p Ω P)
    (X : Matrix (Fin n) (Fin p) ℝ) (ω : Ω)
    (hX : ∀ j, 0 < sampleDeviation (fun k => X k j))
    (fixedCovariates : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (q : ℕ) (C : Matrix (Fin n) (Fin q) ℝ)
    (hcovariates : Submodule.span ℝ
      (Set.range (fun j => WithLp.toLp 2 (fun k => C k j))) = fixedCovariates)
    (rawTrait : EuclideanSpace ℝ (Fin n))
    (hcorrected : phenotype M X ω = olsResidual fixedCovariates rawTrait)
    (lam gamma : ℝ) (hlam : 0 < lam) (hgamma : 2 < gamma)
    (significant : Finset (Fin p) → ℝ → Prop) (rounds : ℕ) (hrounds : 0 < rounds)
    (mixedModelEstimator : (s : Finset (Fin p)) → Matrix (Fin n) s ℝ →
      Matrix (Fin n) (Unit ⊕ Fin q) ℝ → EuclideanSpace ℝ (Fin n) →
      (s → ℝ) × (s → ℝ)) :
    ScreeningRun X (standardizedGenotypes X)
      (WithLp.toLp 2 (Fintype.balance (fun k => phenotype M X ω k))) rawTrait C
      lam gamma significant rounds mixedModelEstimator

end WantedExt.Biology.IterativeSureIndependenceScreeningSCADWanted
