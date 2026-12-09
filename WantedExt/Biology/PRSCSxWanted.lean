/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.LDScore
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.PRSCSxWanted

open MeasureTheory ProbabilityTheory Matrix Filter WithLp
open MathlibExt.Biology.StatisticalGenetics.LDScore
open scoped ENNReal NNReal

/-- Coordinates for residual variances, shared local scales, auxiliary rates, and
population-specific effects. Global SNP identities lie in `Fin M`; `m k` counts those
observed in population `k`. -/
abbrev Coordinates (K M : ℕ) (m : Fin K → ℕ) :=
  Fin K ⊕ (Fin M ⊕ (Fin M ⊕ ((k : Fin K) × Fin (m k))))

/-- The parameter space: real-valued functions on `Coordinates K M m`, one real number for each
residual variance, shared local scale, auxiliary rate and population-specific effect, with the
product Borel structure and volume. -/
abbrev State (K M : ℕ) (m : Fin K → ℕ) := Coordinates K M m → ℝ

/-- Population residual variance `σ_k²`. -/
def residualVariance {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (k : Fin K) : ℝ :=
  z (.inl k)

/-- The single local scale attached to global SNP `j`. -/
def localScale {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (j : Fin M) : ℝ :=
  z (.inr (.inl j))

/-- The auxiliary gamma rate attached to global SNP `j`. -/
def auxiliaryRate {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (j : Fin M) : ℝ :=
  z (.inr (.inr (.inl j)))

/-- The effect of a locally indexed SNP in a discovery population. -/
def effect {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (k : Fin K)
    (j : Fin (m k)) : ℝ := z (.inr (.inr (.inr ⟨k, j⟩)))

/-- The support of the hierarchy: every residual variance, shared local scale and auxiliary rate is
positive, that is `σ_k² > 0` for each population `k` and `ψ_j > 0`, `δ_j > 0` for each global SNP
`j`. -/
def PositiveParameters {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) : Prop :=
  (∀ k, 0 < residualVariance z k) ∧
  (∀ j, 0 < localScale z j) ∧ (∀ j, 0 < auxiliaryRate z j)

/-- The improper residual-variance prior has density `1/s` on positive variance values.
It is a measure, rather than a probability distribution. -/
noncomputable def variancePrior : Measure ℝ :=
  volume.withDensity (fun s => if 0 < s then ENNReal.ofReal (1 / s) else 0)

/-- Independent Gaussian residuals, with covariance `σ_k² I`, in population `k`. -/
noncomputable def residualLaw (n : ℕ) (s : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (s • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Joint prior density relative to parameter volume: `0` unless every `σ_k²`, `ψ_j` and `δ_j` is
positive, and otherwise
`∏_k σ_k⁻² · ∏_j Gamma(ψ_j; a, δ_j) Gamma(δ_j; b, φ) · ∏_k ∏_j N(β_kj; 0, σ_k² ψ_{marker k j} / N_k)`.
Gamma arguments are shape and rate. Given the shared scales and residual variances, all effect
coordinates are independent; the gamma pairs are independent across global SNPs. `marker` aligns
each population's SNPs to global identities, so every occurrence uses the same `ψ_j`; `φ` is
global. -/
noncomputable def priorDensity {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (z : State K M m) : ℝ := by
  classical
  exact if PositiveParameters z then
    (∏ k, 1 / residualVariance z k) *
    (∏ j, gammaPDFReal a (auxiliaryRate z j) (localScale z j) *
      gammaPDFReal b φ (auxiliaryRate z j)) *
    (∏ k, ∏ j, gaussianPDFReal 0
      (Real.toNNReal (residualVariance z k / N k * localScale z (marker k j)))
      (effect z k j)) else 0

/-- Marginal summary statistics `Xᵀ y / N`, conditional on the observed design. -/
noncomputable def marginalSummary (n r : ℕ) (X : Matrix (Fin n) (Fin r) ℝ)
    (y : Fin n → ℝ) (j : Fin r) : ℝ := (∑ i, X i j * y i) / n

/-- Gaussian individual-level likelihood for `y = Xβ + ε`, for positive variances. -/
noncomputable def individualLikelihood {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (X : (k : Fin K) → Matrix (Fin (N k)) (Fin (m k)) ℝ)
    (y : (k : Fin K) → Fin (N k) → ℝ) (z : State K M m) : ℝ :=
  ∏ k, ∏ i, gaussianPDFReal 0 (Real.toNNReal (residualVariance z k))
    (y k i - ∑ j, X k i j * effect z k j)

/-- Summary likelihood
`∏_k (2π σ_k²)^(−N_k/2) exp(−(N_k / (2σ_k²)) (1 − 2 β_kᵀ β̂_k + β_kᵀ D_k β_k))` of summary
statistics `β̂_k` and LD matrices `D_k`, for phenotypes normalized by `∑ y_i² = N_k`. With the
empirical LD it equals the individual likelihood (stated in `prsCSx_specification`); substituting
ancestry-matched reference LD gives the reference-LD likelihood used for inference. -/
noncomputable def summaryLikelihood {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (hat : (k : Fin K) → Fin (m k) → ℝ)
    (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (z : State K M m) : ℝ :=
  ∏ k, (Real.sqrt (2 * Real.pi * residualVariance z k))⁻¹ ^ N k *
    Real.exp (-((N k : ℝ) / (2 * residualVariance z k)) *
      (1 - 2 * ∑ j, effect z k j * hat k j +
        ∑ j, ∑ l, effect z k j * D k j l * effect z k l))

/-- Unnormalized posterior density, including the improper variance prior. -/
noncomputable def jointDensity {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (hat : (k : Fin K) → Fin (m k) → ℝ)
    (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (z : State K M m) : ℝ≥0∞ :=
  ENNReal.ofReal (priorDensity N marker a b φ z * summaryLikelihood N hat D z)

/-- Normalize a finite posterior weight using Mathlib's finite-measure normalization.
A zero weight has the library's Dirac fallback; the wanted statement excludes it. -/
noncomputable def posterior {K M : ℕ} {m : Fin K → ℕ}
    (q : State K M m → ℝ≥0∞) (hq : (volume.withDensity q) Set.univ < ⊤) :
    ProbabilityMeasure (State K M m) :=
  FiniteMeasure.normalize (⟨volume.withDensity q, ⟨hq⟩⟩ : FiniteMeasure (State K M m))

/-- Effect coordinates updated jointly in population `k`. -/
def effectBlock (K M : ℕ) (m : Fin K → ℕ) (k : Fin K) : Finset (Coordinates K M m) :=
  Finset.univ.map ⟨fun j => .inr (.inr (.inr ⟨k, j⟩)), by
    intro i j h
    simpa using h⟩

/-- Scalar updates for variances, local scales, and auxiliary rates, and one effect-vector
block for each discovery population. -/
def blocks (K M : ℕ) (m : Fin K → ℕ) : Finset (Finset (Coordinates K M m)) := by
  classical
  exact (Finset.univ.image fun k => {Sum.inl k}) ∪
    (Finset.univ.image fun j => {Sum.inr (Sum.inl j)}) ∪
    (Finset.univ.image fun j => {Sum.inr (Sum.inr (Sum.inl j))}) ∪
    (Finset.univ.image (effectBlock K M m))

/-- The coordinates held fixed during a block update. -/
def outside {K M : ℕ} {m : Fin K → ℕ} (B : Finset (Coordinates K M m))
    (z : State K M m) : {i : Coordinates K M m // i ∉ B} → ℝ := fun i => z i

/-- A Gibbs update draws the full state conditionally on its coordinates outside `B`.
The conditional-distribution API fixes versions on null conditioning events. -/
noncomputable def gibbsUpdate {K M : ℕ} {m : Fin K → ℕ}
    (μ : ProbabilityMeasure (State K M m)) (B : Finset (Coordinates K M m))
    (z : State K M m) : Measure (State K M m) :=
  condDistrib id (outside B) (μ : Measure (State K M m)) (outside B z)

/-- The matrix `D_k + diag(1 / ψ_{marker k j})`; multiplied by `N_k / σ_k²` it is the conditional
precision of `β_k` (stated in `prsCSx_specification`). -/
noncomputable def effectPrecision {K M : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (z : State K M m) (k : Fin K) : Matrix (Fin (m k)) (Fin (m k)) ℝ :=
  D k + Matrix.diagonal (fun j => (localScale z (marker k j))⁻¹)

/-- The unnormalized weight `x ↦ x^(a − 1 − c_j/2) exp(−δ_j x − s_j / (2x))` for `x > 0` (and `0`
otherwise), where `c_j` counts the population SNPs mapped to global SNP `j` (the populations
containing `j` when the maps are injective) and `s_j` sums `N_k β_kl² / σ_k²` over them: a
generalized inverse Gaussian kernel. `prsCSx_specification` states that it is the full conditional
of the shared `ψ_j`. -/
noncomputable def sharedScaleWeight {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a : ℝ) (z : State K M m)
    (j : Fin M) (x : ℝ) : ℝ≥0∞ := by
  classical
  let count : ℕ := ∑ k, (Finset.univ.filter (fun l => marker k l = j)).card
  let signal := ∑ k, ∑ l, if marker k l = j then
    (N k : ℝ) * effect z k l ^ 2 / residualVariance z k else 0
  exact if 0 < x then ENNReal.ofReal (x ^ (a - 1 - (count : ℝ) / 2) *
    Real.exp (-auxiliaryRate z j * x - signal / (2 * x))) else 0

/-- The marginal density of an effect under `β | ψ ~ N(0, t ψ)`, `ψ | δ ~ Gamma(a, δ)`,
`δ ~ Gamma(b, φ)` (shape and rate):
`x ↦ ∫_0^∞ N(x; 0, t ψ) ∫_0^∞ Gamma(ψ; a, δ) Gamma(δ; b, φ) dδ dψ`, for `t = σ_k² / N_k > 0`. -/
noncomputable def marginalDensity (a b t φ x : ℝ) : ℝ :=
  ∫ ψ in Set.Ioi (0 : ℝ), gaussianPDFReal 0 (Real.toNNReal (t * ψ)) x *
    (∫ δ in Set.Ioi (0 : ℝ), gammaPDFReal a δ ψ * gammaPDFReal b φ δ)

/-- One discovery-population score, using the posterior mean of each effect coordinate. -/
noncomputable def populationScore {K M : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (μ : ProbabilityMeasure (State K M m)) (x : Fin M → ℝ) (k : Fin K) : ℝ :=
  ∑ j, x (marker k j) * ∫ z, effect z k j ∂(μ : Measure (State K M m))

/-- Mean of a discovery-population score in the supplied validation sample. -/
noncomputable def scoreCenter {K M V : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (μ : ProbabilityMeasure (State K M m)) (v : Matrix (Fin V) (Fin M) ℝ)
    (k : Fin K) : ℝ := (∑ i, populationScore marker μ (v i) k) / V

/-- Validation-sample standard deviation, with divisor `V`. -/
noncomputable def scoreScale {K M V : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (μ : ProbabilityMeasure (State K M m)) (v : Matrix (Fin V) (Fin M) ℝ)
    (k : Fin K) : ℝ :=
  Real.sqrt ((∑ i, (populationScore marker μ (v i) k - scoreCenter marker μ v k) ^ 2) / V)

/-- Linear combination of scores standardized using the supplied validation sample. -/
noncomputable def predictor {K M V : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (μ : ProbabilityMeasure (State K M m)) (v : Matrix (Fin V) (Fin M) ℝ)
    (w : Fin K → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ k, w k * ((populationScore marker μ x k - scoreCenter marker μ v k) /
    scoreScale marker μ v k)

/-- **PRS-CSx: coupled continuous shrinkage and summary-statistic inference.**
The hierarchy is `priorDensity`, including the measure `variancePrior`; residuals have
law `residualLaw`. Population SNP lists inject into a common SNP index. Gamma distributions
use shape and rate; effects remain population specific while local scales and `φ` are shared.

For standardized data, the individual likelihood equals the empirical-LD summary likelihood.
Reference LD is positive semidefinite and has an explicit entrywise error bound `τ`; its
likelihood differs by the displayed quadratic exponential factor, rather than being asserted
equal to the individual likelihood. Normalizable, nonzero posterior weights have Gibbs block
updates, with the stated Gaussian effect-block full conditional and generalized inverse
Gaussian shared-scale conditional. For `a = 1`, `b = 1/2`, the
marginal density is symmetric, maximized at zero, concentrates in every neighborhood of zero
as `φ` decreases to zero, and has positive finite `x⁻²` tail asymptotics. There is no atom at zero.

Integrable posterior effects give scores. Validation scores must be nonconstant to standardize
them. Tuning minimizes any supplied validation criterion over a supplied finite nonempty set
of shrinkage/weight candidates; no particular loss or globally optimal continuous tuning is
asserted. Sample standardization uses divisor `N` (and `V` for validation scores). Posterior
propriety, effect integrability, and score nondegeneracy are explicit analytic side conditions.

Source: Y. Ruan, K. Lin and Y.-C. A. Feng, "Improving polygenic prediction in ancestrally diverse
populations", Nature Genetics (2022), Methods, "PRS-CSx",
https://doi.org/10.1038/s41588-022-01054-7; T. Ge et al., Nature Communications (2019), PRS-CS. -/
public theorem_wanted prsCSx_specification (K M V : ℕ) (m N : Fin K → ℕ)
    (hK : 0 < K) (hM : 0 < M) (hV : 0 < V) (hN : ∀ k, 0 < N k)
    (hm : ∀ k, 0 < m k) (marker : (k : Fin K) → Fin (m k) → Fin M)
    (hmarker : ∀ k, Function.Injective (marker k))
    (X : (k : Fin K) → Matrix (Fin (N k)) (Fin (m k)) ℝ)
    (y : (k : Fin K) → Fin (N k) → ℝ) (hX : ∀ k, IsStandardized (X k))
    (hy : ∀ k, IsStandardized (fun i (_ : Fin 1) => y k i))
    (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hD : ∀ k, (D k).PosSemidef) (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (hLD : ∀ k j l, |D k j l - ldCorr (X k) j l| ≤ τ k)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (C : Type) [Fintype C] [Nonempty C] (φ : C → ℝ) (hφ : ∀ c, 0 < φ c)
    (weights : C → Fin K → ℝ) (validation : Matrix (Fin V) (Fin M) ℝ)
    (validationY : Fin V → ℝ) (loss : (Fin V → ℝ) → (Fin V → ℝ) → ℝ)
    (hfinite : ∀ c, (volume.withDensity
      (jointDensity N marker a b (φ c) (fun k => marginalSummary (N k) (m k) (X k) (y k)) D))
      Set.univ < ⊤)
    (hpositive : ∀ c, 0 < (volume.withDensity
      (jointDensity N marker a b (φ c) (fun k => marginalSummary (N k) (m k) (X k) (y k)) D))
      Set.univ) :
    let hat := fun k => marginalSummary (N k) (m k) (X k) (y k)
    let q := fun c => jointDensity N marker a b (φ c) hat D
    let μ := fun c => posterior (q c) (hfinite c)
    (∀ z : State K M m, PositiveParameters z →
      individualLikelihood N X y z =
        summaryLikelihood N hat (fun k => ldCorr (X k)) z ∧
      summaryLikelihood N hat D z = individualLikelihood N X y z *
        Real.exp (-∑ k, (N k : ℝ) / (2 * residualVariance z k) *
          ∑ j, ∑ l, effect z k j * (D k j l - ldCorr (X k) j l) * effect z k l)) ∧
    (∀ c B, B ∈ blocks K M m →
      (μ c : Measure (State K M m)).bind (gibbsUpdate (μ c) B) = μ c) ∧
    (∀ c k, ∀ᵐ z ∂(μ c : Measure (State K M m)),
      (gibbsUpdate (μ c) (effectBlock K M m k) z).map
        (fun u => toLp 2 (fun j => effect u k j)) =
      multivariateGaussian (toLp 2 ((effectPrecision marker D z k)⁻¹ *ᵥ hat k))
        ((residualVariance z k / N k) • (effectPrecision marker D z k)⁻¹)) ∧
    (∀ c j, ∀ᵐ z ∂(μ c : Measure (State K M m)),
      let ρ : Measure ℝ := volume.withDensity (sharedScaleWeight N marker a z j)
      (gibbsUpdate (μ c) {Sum.inr (Sum.inl j)} z).map (fun u => localScale u j) =
        (ρ Set.univ)⁻¹ • ρ) ∧
    (a = 1 → b = 1 / 2 → ∀ c t, 0 < t →
      (∀ x, marginalDensity a b t (φ c) (-x) = marginalDensity a b t (φ c) x ∧
        marginalDensity a b t (φ c) x ≤ marginalDensity a b t (φ c) 0) ∧
      (volume.withDensity (fun x => ENNReal.ofReal (marginalDensity a b t (φ c) x))) {0} = 0 ∧
      (∃ L : ℝ, 0 < L ∧ Tendsto (fun x => x ^ 2 * marginalDensity a b t (φ c) x)
        atTop (nhds L)) ∧
      (∀ r : ℝ, 0 < r → Tendsto
        (fun f => ∫ x in Set.Icc (-r) r, marginalDensity a b t f x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))) ∧
    ((∀ c k j, Integrable (fun z => effect z k j) (μ c : Measure (State K M m))) →
      (∀ c k, 0 < scoreScale marker (μ c) validation k) →
      (∀ c k, IsStandardized (fun i (_ : Fin 1) =>
        (populationScore marker (μ c) (validation i) k - scoreCenter marker (μ c) validation k) /
          scoreScale marker (μ c) validation k)) ∧
      ∃ best : C, (∀ c, loss validationY
        (fun i => predictor marker (μ best) validation (weights best) (validation i)) ≤
        loss validationY (fun i => predictor marker (μ c) validation (weights c) (validation i))) ∧
        ∀ x, predictor marker (μ best) validation (weights best) x =
          ∑ k, weights best k *
            ((∑ j, x (marker k j) * ∫ z, effect z k j ∂(μ best : Measure (State K M m)) -
              scoreCenter marker (μ best) validation k) / scoreScale marker (μ best) validation k))

end WantedExt.Biology.PRSCSxWanted
