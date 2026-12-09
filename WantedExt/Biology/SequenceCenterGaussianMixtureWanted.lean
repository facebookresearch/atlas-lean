/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
public import Mathlib.Data.List.MinMax
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

@[expose] public section

namespace WantedExt.Biology.SequenceCenterGaussianMixtureWanted

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
open scoped ENNReal NNReal

/-- A state for `N` observations: a number `n` and a parameter `(π, σ², c)` for `n + 1` clusters,
with weights `π : Fin (n + 1) → ℝ`, variances `σ² : Fin (n + 1) → ℝ` and centers
`c : Fin (n + 1) → Fin N` given as indices into the observations. -/
abbrev State (N : ℕ) :=
  Σ n : ℕ, (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin N)

/-- A sampler state: a number `n`, a parameter `(π, σ², c)` for `n + 1` clusters as in `State`, and
labels `z : Fin N → Fin (n + 1)`, the cluster currently assigned to each observation. -/
abbrev SamplerState (N : ℕ) :=
  Σ n : ℕ, ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ×
    (Fin (n + 1) → Fin N)) × (Fin N → Fin (n + 1))

/-- Forget labels when evaluating the parameter-marginal posterior. -/
def parameters {N : ℕ} (s : SamplerState N) : State N :=
  ⟨s.1, s.2.1⟩

/-- For bounds `L` and `U`, a state `(n, (π, σ², c))` is valid when every weight is positive and the
weights sum to `1`, every variance lies in `[L, U]`, and `c` is injective (centers chosen
without replacement among the observation indices). -/
def Valid {N : ℕ} (L U : ℝ) (s : State N) : Prop :=
  (∀ j, 0 < s.2.1 j) ∧ (∑ j, s.2.1 j) = 1 ∧
    (∀ j, s.2.2.1 j ∈ Icc L U) ∧ Function.Injective s.2.2.2

/-- The joint posterior on states: for each `n`, the posterior `paramPosterior D x n γ α β L U` of
the parameters given `n + 1` clusters, placed on the states with `n + 1` clusters and weighted
by `clusterWeight r D x γ α β L U n` divided by the total
`∑' m, clusterWeight r D x γ α β L U m`. -/
noncomputable def jointPosterior {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ)
    (x : Fin N → X) (γ α β L U : ℝ) : Measure (State N) :=
  (∑' n, clusterWeight r D x γ α β L U n)⁻¹ • Measure.sum (fun n =>
    clusterWeight r D x γ α β L U n •
      (paramPosterior D x n γ α β L U).map (Sigma.mk n))

/-- Conditional label law given the parameters and observations: the product of the
responsibilities, written as complete-data likelihood divided by mixture likelihood. -/
noncomputable def conditionalLabels {X : Type*} {N : ℕ} (D : X → X → ℝ)
    (x : Fin N → X) (s : State N) : Measure (Fin N → Fin (s.1 + 1)) :=
  Measure.count.withDensity fun z =>
    ENNReal.ofReal (labelProb s.2 z * condLikelihood D x s.2 z / likelihood D x s.2)

/-- The sampler targets the parameter posterior augmented by its conditional label law. -/
noncomputable def augmentedPosterior {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ)
    (x : Fin N → X) (γ α β L U : ℝ) : Measure (SamplerState N) :=
  (jointPosterior r D x γ α β L U).bind fun s =>
    (conditionalLabels D x s).map fun z => ⟨s.1, s.2, z⟩

/-- Lebesgue measure in simplex coordinates and variances, and counting measure on centers
and positive component counts; this fixes the reference measure for posterior maximization. -/
noncomputable def referenceMeasure (N : ℕ) : Measure (State N) :=
  Measure.sum fun n =>
    (((volume : Measure (Fin n → ℝ)).map simplexCompletion).prod
      ((volume : Measure (Fin (n + 1) → ℝ)).prod
        (Measure.count : Measure (Fin (n + 1) → Fin N)))).map (Sigma.mk n)

/-- For a state `s = (n, (π, σ², c))`, the score is `0` unless `s` is `Valid L U`, and otherwise the
product of the Poisson(`r`) mass of `n + 1`; the Dirichlet(`γ, …, γ`) density of
`(π 0, …, π (n - 1))` (unnormalized density divided by the multivariate Beta function); for each
`j`, the inverse-gamma(`α`, `β`) density at `σ² j`, `gammaPDF α β (σ² j)⁻¹ * ((σ² j)⁻¹) ^ 2`,
divided by the inverse-gamma mass of `[L, U]`; the center prior mass of `c`; and the likelihood
of `(π, σ², c)`. -/
noncomputable def posteriorScore {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ)
    (x : Fin N → X) (γ α β L U : ℝ) (s : State N) : ℝ≥0∞ := by
  classical
  exact if Valid L U s then
    poissonMeasure r {s.1 + 1} *
      (dirichletDensity (fun _ : Fin (s.1 + 1) => γ)
        (fun j : Fin s.1 => s.2.1 j.castSucc) /
          ENNReal.ofReal (multiBeta (fun _ : Fin (s.1 + 1) => γ))) *
      (∏ j, gammaPDF α β (s.2.2.1 j)⁻¹ *
        ENNReal.ofReal ((s.2.2.1 j)⁻¹ ^ 2) /
          invGammaMeasure α β (Icc L U)) *
      centerPrior N (s.1 + 1) {s.2.2.2} *
      ENNReal.ofReal (likelihood D x s.2)
    else 0

/-- Component density at an observation, using its assigned center and that cluster's variance. -/
noncomputable def assignedDensity {X : Type*} {N : ℕ} (D : X → X → ℝ)
    (x : Fin N → X) (s : SamplerState N) (i : Fin N) : ℝ :=
  kernel D (s.2.1.2.1 (s.2.2 i)) (x i) (x (s.2.1.2.2 (s.2.2 i)))

/-- At the birth/death stage, a birth adds one unused observation index to the center set. -/
def IsBirthAt {N : ℕ} (s : SamplerState N) (i : Fin N) (t : SamplerState N) : Prop :=
  t.1 = s.1 + 1 ∧ i ∉ range s.2.1.2.2 ∧
    range t.2.1.2.2 = insert i (range s.2.1.2.2)

/-- A complete iteration changes the component count by at most one; centers may be updated. -/
def IsMove {N : ℕ} (s t : SamplerState N) : Prop :=
  t.1 = s.1 ∨ t.1 = s.1 + 1 ∨ s.1 = t.1 + 1

/-- The OTU state is the first maximum parameter-posterior-density state retained after burn-in.
Labels are marginalized when scoring. No state is returned when no samples remain. -/
noncomputable def otuState {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ)
    (x : Fin N → X) (γ α β L U : ℝ) (samples : List (SamplerState N))
    (burnin : ℕ) : Option (State N) :=
  ((samples.drop burnin).map parameters).argmax (posteriorScore r D x γ α β L U)

/-- Posterior-targeting birth–death sampling with proposal `Q`, acceptance probability `a`, accepted
birth/death kernel `B`, fixed-count update `G` and complete iteration `K`: `Q`, `B`, `G`, `K`
are Markov kernels; `a` is measurable with `a s t ≤ 1`;
`B s = (Q s).withDensity (a s) + (1 - ∫⁻ t, a s t ∂Q s) • dirac s`; `K = G ∘ₖ B`; `K` leaves
`augmentedPosterior` invariant; and from every sampler state with valid parameters, `K ^ n`
converges to `augmentedPosterior` in total variation.

Moreover, for every sampler state `s` with valid parameters: `Q s`-almost every `t` is valid,
has the same count or satisfies `IsBirthAt s i t` or `IsBirthAt t i s` for some `i`, and has
`0 < a s t`; `G s`-almost every `t` is valid with the same count; `K s`-almost every `t` is
valid with `IsMove s t`; every unused index `i` has `0 < Q s {t | IsBirthAt s i t}`; if `s` has
at least two clusters, `0 < Q s {t | ∃ i, IsBirthAt t i s}`; and for unused `i`, `j`,
`assignedDensity D x s j ≤ assignedDensity D x s i` implies
`Q s {t | IsBirthAt s i t} ≤ Q s {t | IsBirthAt s j t}`. -/
def IsSampler {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ) (x : Fin N → X)
    (γ α β L U : ℝ) (K B Q G : Kernel (SamplerState N) (SamplerState N))
    (a : SamplerState N → SamplerState N → ℝ≥0∞) : Prop :=
  IsMarkovKernel Q ∧ IsMarkovKernel B ∧ IsMarkovKernel G ∧ IsMarkovKernel K ∧
    Measurable (Function.uncurry a) ∧ (∀ s t, a s t ≤ 1) ∧
    (∀ s, B s = (Q s).withDensity (a s) +
      (1 - ∫⁻ t, a s t ∂Q s) • Measure.dirac s) ∧
    K = G ∘ₖ B ∧
    K.Invariant (augmentedPosterior r D x γ α β L U) ∧
    (∀ s, Valid L U (parameters s) →
      Filter.Tendsto (fun n : ℕ =>
        etvDist ((K ^ n) s) (augmentedPosterior r D x γ α β L U))
        Filter.atTop (nhds 0)) ∧
    (∀ s, Valid L U (parameters s) → ∀ᵐ t ∂Q s,
      Valid L U (parameters t) ∧
        (t.1 = s.1 ∨ (∃ i, IsBirthAt s i t) ∨ ∃ i, IsBirthAt t i s) ∧ 0 < a s t) ∧
    (∀ s, Valid L U (parameters s) → ∀ᵐ t ∂G s,
      Valid L U (parameters t) ∧ t.1 = s.1) ∧
    (∀ s, Valid L U (parameters s) → ∀ᵐ t ∂K s,
      Valid L U (parameters t) ∧ IsMove s t) ∧
    (∀ s, Valid L U (parameters s) → ∀ i, i ∉ range s.2.1.2.2 →
      0 < Q s {t | IsBirthAt s i t}) ∧
    (∀ s, Valid L U (parameters s) → 0 < s.1 →
      0 < Q s {t | ∃ i, IsBirthAt t i s}) ∧
    (∀ s, Valid L U (parameters s) → ∀ i j,
      i ∉ range s.2.1.2.2 → j ∉ range s.2.1.2.2 →
      assignedDensity D x s j ≤ assignedDensity D x s i →
        Q s {t | IsBirthAt s i t} ≤ Q s {t | IsBirthAt s j t})

/-- **CROP distance-based Gaussian mixture with sequence centers and birth–death sampling.**
For nonempty observations and a nonnegative dissimilarity in percent supplied by banded
pairwise alignment, use `joint`, `kernel`, `likelihood`, `labelProb` and `condLikelihood` of
`Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture`. The weights have its
symmetric Dirichlet prior, the variances its independent restricted inverse-gamma priors,
and centers its uniform prior without replacement on observation indices. The positive
component count has Poisson weights at `n + 1`; zero and counts exceeding the sample size
have zero posterior mass. Positive hyperparameters and `0 < L < U` ensure normalization.

The requested data are a birth/death proposal `Q`, its accepted transition `B`, a fixed-count
update kernel `G`, and the complete iteration `K = G ∘ₖ B`, satisfying `IsSampler`. The
sampler records the current labels and targets `augmentedPosterior`, whose conditional label
law uses the responsibilities; its parameter marginal is `jointPosterior`. Birth
mass is nonincreasing in the density at each sequence's assigned center with its assigned
cluster's variance, rather than ordered by raw distance across different clusters. The
birth/death stage preserves existing centers when adding a proposed center, while the
subsequent fixed-count stage may update all centers, weights, variances and labels.

The complete chain is stationary for the augmented posterior and converges to it in total
variation from every valid labeled start. This is an interface specification of the page's
ergodic birth–death MCMC procedure: no particular proposal formula, continuous-time clock,
convergence rate or global maximizer is asserted. The density identity fixes the
parameter-marginal `posteriorScore`. A finite trajectory of `K`, started at a valid state, is
summarized by `otuState`, which drops the burn-in prefix and selects the greatest parameter
posterior density among retained iterations, marginalizing labels for scoring. The selected
state's component count, centers and parameters define the OTUs.

The settings `[1, 9/4]` and `[9/4, 25/4]` give standard deviation intervals `[1, 3/2]` and
`[3/2, 5/2]` by `sqrt_mem_Icc_one_iff` and `sqrt_mem_Icc_nine_quarters_iff`. The reported
resolutions are about 3% and 5%, respectively, rather than exact dissimilarity cutoffs.
Repeated sequence values remain allowed: without replacement refers to observation indices.

Sources: X. Hao, R. Jiang and T. Chen, *Bioinformatics* 27 (2011), 611–618, Methods,
"Gaussian mixture model", "The birth–death process" and "Prior setting",
<https://doi.org/10.1093/bioinformatics/btq725>, PMCID PMC3042185;
M. Stephens, *Annals of Statistics* 28 (2000), 40–74,
<https://doi.org/10.1214/aos/1016120364>. -/
public def_wanted birthDeathSampler {X : Type*} {N : ℕ} (D : X → X → ℝ)
    (x : Fin N → X) (hN : 0 < N) (hD : ∀ i j, 0 ≤ D (x i) (x j))
    (r : ℝ≥0) (hr : 0 < r) (γ α β L U : ℝ)
    (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (hLU : L < U) :
    {p : Kernel (SamplerState N) (SamplerState N) ×
        Kernel (SamplerState N) (SamplerState N) ×
        Kernel (SamplerState N) (SamplerState N) ×
        Kernel (SamplerState N) (SamplerState N) ×
        (SamplerState N → SamplerState N → ℝ≥0∞) //
      IsSampler r D x γ α β L U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ∧
        IsProbabilityMeasure (jointPosterior r D x γ α β L U) ∧
        IsProbabilityMeasure (augmentedPosterior r D x γ α β L U) ∧
        (augmentedPosterior r D x γ α β L U).map parameters =
          jointPosterior r D x γ α β L U ∧
        jointPosterior r D x γ α β L U = (referenceMeasure N).withDensity
          (fun s => posteriorScore r D x γ α β L U s /
            ∑' n, clusterWeight r D x γ α β L U n)}

end WantedExt.Biology.SequenceCenterGaussianMixtureWanted
