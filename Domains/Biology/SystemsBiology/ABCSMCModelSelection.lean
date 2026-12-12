/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Sampling.RandomImportanceWeight
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# ABC SMC model selection on the joint model–parameter space

A joint particle is `x : Σ m, Θ m`; different models need not have the same parameter
space. We index the previous particles by model, so the parameter mixture never applies a
kernel to a parameter of a different model. All definitions concern one population at a
given nonnegative tolerance; they can be used at each tolerance in a decreasing schedule.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ABCSMC

/-- For a discrepancy from the observed data, a nonnegative tolerance `ε`, and `n + 1`
simulations, the fraction within tolerance counts successes including equality and divides
by `n + 1`. This is also the first-population raw weight for a draw from the joint prior;
with one replicate an accepted particle has weight one.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.1–2.2,
doi:10.1093/bioinformatics/btp619. -/
def acceptanceFraction {D : Type*} {n : ℕ} (δ : D → ℝ≥0) (ε : ℝ≥0)
    (sim : Fin (n + 1) → D) : ℝ≥0 :=
  (∑ i, if δ (sim i) ≤ ε then 1 else 0) / (n + 1 : ℕ)

/-- For a measurable acceptance set `{d | δ d ≤ ε}` and `n + 1` replicates on one seed
space, each with the same simulator probability law `L`, the expectation of the acceptance
fraction is `L {d | δ d ≤ ε}`. Independence of the replicates is not required.

Sources: Derived here by linearity from the replicate indicator average in T. Toni and
M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.2, doi:10.1093/bioinformatics/btp619. -/
theorem integral_acceptanceFraction {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    {n : ℕ} (δ : D → ℝ≥0) (ε : ℝ≥0) (hs : MeasurableSet {d | δ d ≤ ε})
    (L : ProbabilityMeasure D) (ν : Measure Ω) (sim : Fin (n + 1) → Ω → D)
    (hlaw : ∀ i, HasLaw (sim i) (L : Measure D) ν) :
    (∫ ω, (acceptanceFraction δ ε (fun i ↦ sim i ω) : ℝ) ∂ν) =
      (L : Measure D).real {d | δ d ≤ ε} := by
  let s : Set D := {d | δ d ≤ ε}
  let hit : D → ℝ := s.indicator 1
  have hi : Integrable hit (L : Measure D) := (integrable_const (1 : ℝ)).indicator hs
  have hrep (ω : Ω) : (acceptanceFraction δ ε (fun i ↦ sim i ω) : ℝ) =
      (∑ i, hit (sim i ω)) / (n + 1 : ℕ) := by
    simp only [acceptanceFraction, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : δ (sim i ω) ≤ ε <;> simp [hit, s, h]
  have hmean (i : Fin (n + 1)) : (∫ ω, hit (sim i ω) ∂ν) = (L : Measure D).real s :=
    ((hlaw i).integral_comp hi.aestronglyMeasurable).trans (integral_indicator_one hs)
  simp_rw [hrep]
  rw [integral_div, integral_finsetSum Finset.univ (f := fun i ω ↦ hit (sim i ω))
    (fun i _ ↦ (hlaw i).integrable_comp hi)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The unnormalized joint ABC target at `x = (m, θ)` is `P(m) P(θ | m)` times the
probability, under the simulator at `x`, that the discrepancy from the observations is at
most `ε`. Model priors and conditional parameter densities are nonnegative; the simulator
law is a probability measure. A posterior density requires division by finite positive
evidence and a measurable acceptance set.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §§1–2,
doi:10.1093/bioinformatics/btp619. -/
def targetDensity {M D : Type*} {Θ : M → Type*} [MeasurableSpace D]
    (prior : M → ℝ≥0) (paramPrior : (m : M) → Θ m → ℝ≥0) (L : Sigma Θ → ProbabilityMeasure D)
    (δ : D → ℝ≥0) (ε : ℝ≥0) (x : Sigma Θ) : ℝ :=
  ((prior x.1 * paramPrior x.1 x.2 : ℝ≥0) : ℝ) * (L x : Measure D).real {d | δ d ≤ ε}

/-- For finitely many models and finitely many particles of each model, the model marginal
estimate is the sum of the nonnegative raw weights in that model divided by the total over
all particles. It is a probability estimate for positive total and is zero for zero total.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS3,
doi:10.1093/bioinformatics/btp619. -/
def modelPosterior {M : Type*} {I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (m : M) : ℝ≥0 :=
  (∑ i, w m i) / ∑ k, ∑ i, w k i

/-- In any finite population of particles grouped by model with nonnegative raw weights,
the model marginal is the sum within the model of the individually normalized weights.
For zero total both sides vanish.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS3,
doi:10.1093/bioinformatics/btp619. -/
theorem modelPosterior_eq_sum {M : Type*} {I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (m : M) :
    modelPosterior w m = ∑ i, w m i / (∑ k, ∑ j, w k j) := Finset.sum_div ..

/-- For finitely many models with finite particle sets and nonnegative raw weights of
nonzero total, the normalized model marginal estimates sum to one.

Sources: Derived here from normalization in T. Toni and M. P. H. Stumpf, *Bioinformatics*
26 (2010), §2.1, MS3, doi:10.1093/bioinformatics/btp619. -/
theorem sum_modelPosterior {M : Type*} {I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (h : (∑ m, ∑ i, w m i) ≠ 0) :
    ∑ m, modelPosterior w m = 1 := by
  simp only [modelPosterior, ← Finset.sum_div, div_self h]

/-- With unit weights in a finite rejection sample the marginal estimate for model `m`
is its accepted count divided by the total accepted count. An empty sample gives zero.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2, ABC rejection,
doi:10.1093/bioinformatics/btp619. -/
theorem modelPosterior_unit {M : Type*} (I : M → Type*) [Fintype M] [∀ m, Fintype (I m)]
    (m : M) : modelPosterior (fun k (_ : I k) ↦ 1) m =
      (Fintype.card (I m) : ℝ≥0) / Fintype.card (Sigma I) := by
  simp [modelPosterior, Fintype.card_sigma]

/-- Within model `m`, the empirical conditional posterior mass of a parameter set `A` is
its particles' weight in `A` divided by their total weight. The model's particle set is
finite, its weights nonnegative, and division returns zero if the model has zero mass;
only a positive-weight model has an empirical conditional probability law.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, marginalization
after MS3, doi:10.1093/bioinformatics/btp619. -/
def parameterPosterior {M : Type*} {Θ I : M → Type*} [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (θ : (m : M) → I m → Θ m) (m : M) (A : Set (Θ m)) : ℝ≥0 :=
  (∑ i, A.indicator (fun _ ↦ w m i) (θ m i)) / ∑ i, w m i

/-- The finite Bayes-factor estimate in favor of `a` over `b` is the ratio of their
posterior odds to their prior odds: `post(a) prior(b) / (post(b) prior(a))`. The marginal
`post` comes from the finite weighted population. No finite estimate is returned if either
prior or the reference model's estimated posterior is zero.

Sources: Derived from Bayes' rule in T. Toni and M. P. H. Stumpf, *Bioinformatics* 26
(2010), §§1–2 and Fig. 4, doi:10.1093/bioinformatics/btp619. -/
def bayesFactorEstimate {M : Type*} {I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (prior : M → ℝ≥0) (a b : M) : Option ℝ≥0 :=
  if prior a = 0 ∨ prior b = 0 ∨ modelPosterior w b = 0 then none
  else some (modelPosterior w a * prior b / (modelPosterior w b * prior a))

/-- For models `m`, parameter spaces `Θ m`, and particle index sets `I m`, the inputs to
one later-population proposal are previous particle weights and parameters together with
the model transition masses and the within-model parameter transition densities. The data
store nonnegative scores; the density interpretation uses normalized transition laws.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.1–2.2,
doi:10.1093/bioinformatics/btp619. -/
structure Perturbation {M : Type*} (Θ I : M → Type*) where
  /-- Nonnegative previous particle weights, indexed first by model and then by particle.

Sources: Toni and Stumpf, §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
  weight : (m : M) → I m → ℝ≥0
  /-- Parameter of each previous particle, in the space of its own model.

Sources: Toni and Stumpf, §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
  parameter : (m : M) → I m → Θ m
  /-- Model transition mass `KM(destination | source)`, taking the source argument first.

Sources: Toni and Stumpf, §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
  modelKernel : M → M → ℝ≥0
  /-- Parameter transition density `KP_m(new | old)`, taking model, old, then new parameter.

Sources: Toni and Stumpf, §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
  parameterKernel : (m : M) → Θ m → Θ m → ℝ≥0

/-- At `x = (m, θ)` the joint proposal score is the previous model marginal mixed through
`KM`, times the weighted mixture of `KP_m(θ | θ_j)` over previous particles of the
*destination* model, divided by that model's previous weight total. The model and particle
index sets are finite. Empty or zero-weight destination fibers give zero, not a replacement
parameter law. This is the proposal density for normalized kernels, positive total weight
and a model move that lands only in positive-weight fibers.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.1 and
denominator `S` in MS2.2, doi:10.1093/bioinformatics/btp619. -/
def Perturbation.density {M : Type*} {Θ I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (Q : Perturbation Θ I) (x : Sigma Θ) : ℝ≥0 :=
  (∑ k, modelPosterior Q.weight k * Q.modelKernel k x.1) *
    ((∑ i, Q.weight x.1 i * Q.parameterKernel x.1 (Q.parameter x.1 i) x.2) /
      ∑ i, Q.weight x.1 i)

/-- The unnormalized later-population weight at `(m, θ)` is the model prior times its
conditional parameter prior density times the acceptance fraction of the `n + 1` replicate
datasets, divided by the two-stage proposal density. The model and particle sets are
finite, densities and weights nonnegative. Zero prior or no successful replicate yields
zero weight. Division at zero proposal is totalized to zero, not an off-support correction.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.2,
doi:10.1093/bioinformatics/btp619. -/
def Perturbation.weightUpdate {M D : Type*} {Θ I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    {n : ℕ} (Q : Perturbation Θ I) (prior : M → ℝ≥0) (paramPrior : (m : M) → Θ m → ℝ≥0)
    (δ : D → ℝ≥0) (ε : ℝ≥0) (x : Sigma Θ) (sim : Fin (n + 1) → D) : ℝ≥0 :=
  prior x.1 * paramPrior x.1 x.2 * acceptanceFraction δ ε sim / Q.density x

/-- For finite model and particle sets and arbitrary model-specific parameter spaces,
let `μ` be a reference measure on their disjoint union. Suppose the joint proposal density
is a.e. measurable and the ABC target vanishes a.e. where the proposal vanishes. At each
joint point each of the `n + 1` replicate simulations has its specified probability law,
and the tolerance event is measurable. The iterated integral of the *raw* update times a
real test function, over simulator seeds and then the proposal, equals the integral of the
test function times the unnormalized ABC target. These are expectations when the proposal
is a probability density and the observables integrable; this is not an unbiasedness claim
for self-normalized weights or for particles conditional on acceptance.

Sources: Derived here from T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010),
§2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
theorem Perturbation.integral_weightUpdate {M D Ω : Type*} {Θ I : M → Type*}
    [Fintype M] [∀ m, Fintype (I m)] [MeasurableSpace (Sigma Θ)] [MeasurableSpace D]
    [MeasurableSpace Ω] {n : ℕ} (Q : Perturbation Θ I) (prior : M → ℝ≥0)
    (paramPrior : (m : M) → Θ m → ℝ≥0) (δ : D → ℝ≥0) (ε : ℝ≥0)
    (hs : MeasurableSet {d | δ d ≤ ε}) (μ : Measure (Sigma Θ)) (ν : Sigma Θ → Measure Ω)
    (L : Sigma Θ → ProbabilityMeasure D) (sim : Sigma Θ → Fin (n + 1) → Ω → D)
    (hlaw : ∀ x i, HasLaw (sim x i) (L x : Measure D) (ν x)) (f : Sigma Θ → ℝ)
    (hq : AEMeasurable Q.density μ)
    (hcover : ∀ᵐ x ∂μ, Q.density x = 0 → targetDensity prior paramPrior L δ ε x = 0) :
    (∫ x, (∫ ω, (Q.weightUpdate prior paramPrior δ ε x (fun i ↦ sim x i ω) : ℝ) * f x ∂ν x)
      ∂(μ.withDensity fun x ↦ (Q.density x : ℝ≥0∞))) =
      ∫ x, targetDensity prior paramPrior L δ ε x * f x ∂μ := by
  let p (x : Sigma Θ) := prior x.1 * paramPrior x.1 x.2
  let b (x : Sigma Θ) (ω : Ω) := (acceptanceFraction δ ε (fun i ↦ sim x i ω) : ℝ)
  have hb (x : Sigma Θ) : (∫ ω, b x ω ∂ν x) = (L x : Measure D).real {d | δ d ≤ ε} :=
    integral_acceptanceFraction δ ε hs (L x) (ν x) (sim x) (hlaw x)
  have hc : ∀ᵐ x ∂μ, Q.density x = 0 → (p x : ℝ) * (∫ ω, b x ω ∂ν x) = 0 := by
    simpa only [hb, p, targetDensity] using hcover
  simpa only [weightUpdate, targetDensity, NNReal.coe_div, NNReal.coe_mul, hb, p, b] using
    integral_randomWeight_div_proposal μ ν p Q.density b f hq hc

end ABCSMC

end
