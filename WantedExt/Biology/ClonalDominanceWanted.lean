/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Demography.ClonalDominance.Limits
public import MathlibExt.Probability.InhomogeneousPoissonProcess
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Clonal composition and replacement under Poisson immigration -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
open Domains.Biology.Demography.ClonalDominance

@[expose] public section

namespace WantedExt.Biology.ClonalDominance

/-- Cumulative immigration intensity, the integral of the instantaneous immigration rate.

Source: Hyrien and Yanev, [PMC11161549, §§3.2–3.3 and 5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def cumulative (r : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in 0..t, r s

/-- A time-inhomogeneous Poisson immigration law with one founder per arrival. Epoch `k`
is the `(k+1)`-st arrival, possibly infinite if fewer than `k+1` arrivals occur.

Source: Hyrien and Yanev, [PMC11161549, §§3.2–3.3, 3.5.2 and 5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
structure Immigration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  /-- Instantaneous arrival intensity. -/
  rate : ℝ → ℝ
  /-- The intensity is nonnegative at nonnegative times. -/
  rate_nonneg : ∀ t ≥ 0, 0 ≤ rate t
  /-- The intensity integrates to finite mass on bounded intervals. -/
  locally_integrable : ∀ t : ℝ≥0, IntervalIntegrable rate volume 0 (t : ℝ)
  /-- Calendar-time count of arrivals. -/
  arrivals : ℝ≥0 → Ω → ℕ
  /-- Successive arrival epochs. -/
  epoch : ℕ → Ω → ℝ≥0∞
  /-- There are no founders at time zero. -/
  ae_zero : ∀ᵐ ω ∂P, arrivals 0 ω = 0
  /-- Finite arrival times are strictly ordered, with never-arrived times at the end. -/
  ae_ordered : ∀ᵐ ω ∂P, Monotone (fun k => epoch k ω) ∧
    ∀ i j, i < j → epoch j ω ≠ ⊤ → epoch i ω < epoch j ω
  /-- A finite epoch is counted exactly from its arrival time onward. -/
  ae_count : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (k : ℕ), epoch k ω ≤ (t : ℝ≥0∞) ↔ k < arrivals t ω
  /-- The process has independent increments. -/
  independent_increments : HasIndepIncrements arrivals P
  /-- The increment over `(s,t]` has Poisson mean `R(t)−R(s)`. -/
  increment : ∀ {s t : ℝ≥0}, s ≤ t → HasLaw (fun ω => arrivals t ω - arrivals s ω)
    (poissonMeasure (cumulative rate t - cumulative rate s).toNNReal) P

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}

/-- Conditional Bellman–Harris laws: at a fixed clone mark `e`, all potential cells have
independent lifetime/offspring pairs, each with the product law of the clone's two marginals.
The offspring law has support `{0,2}`; the used descendant paths cannot change this mark.

Source: Hyrien and Yanev, [PMC11161549, §§3.4 and 5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
structure IsFamilyKernel (C : Ξ → CloneParameters) (Q : Kernel Ξ Genealogy) : Prop where
  /-- Lifetimes are not concentrated on an arithmetic progression, as in §3.4. -/
  nonlattice : ∀ (e : Ξ) (b d : ℝ), 0 < d →
    ((C e).lifetime : Measure ℝ) (range (fun j : ℤ => b + d * (j : ℝ))) < 1
  /-- The conditional genealogy law is a probability measure. -/
  probability : IsMarkovKernel Q
  /-- A single cell's lifetime and offspring count have their conditional product law. -/
  cell_law : ∀ e (v : List Bool), HasLaw (fun ξ : Genealogy => (ξ.1 v, ξ.2 v))
    (((C e).lifetime : Measure ℝ).prod (offspring (C e))) (Q e)
  /-- Different potential cells use independent marks within a family. -/
  cell_independent : ∀ e, iIndepFun (fun (v : List Bool) (ξ : Genealogy) => (ξ.1 v, ξ.2 v)) (Q e)

/-- The full model: independent founders with identically distributed marks and conditional
family histories, independent of immigration. Counts are read from live cells rather than
from generation sizes. The pathwise finiteness condition records nonexplosion of the model.

Source: Hyrien and Yanev, [PMC11161549, Assumption (A3), §§3.5.2 and 5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
structure Model (Ω Ξ : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) where
  /-- Founder arrival process. -/
  immigration : Immigration P
  /-- Offspring and lifetime parameters given a clone mark. -/
  parameters : Ξ → CloneParameters
  /-- Common law of founder marks. -/
  marks : ProbabilityMeasure Ξ
  /-- Conditional law of the independent cells given their founder mark. -/
  kernel : Kernel Ξ Genealogy
  /-- The kernel is the single-type binary family law. -/
  is_family_kernel : IsFamilyKernel parameters kernel
  /-- Realized clone mark for each founder. -/
  mark : ℕ → Ω → Ξ
  /-- Realized genealogy for each founder. -/
  family : ℕ → Ω → Genealogy
  /-- A founder mark and its genealogy have the joint law of marking followed by branching. -/
  joint_law : ∀ k, HasLaw (fun ω => (mark k ω, family k ω))
    ((marks : Measure Ξ).compProd kernel) P
  /-- Different founders' marked histories are independent. -/
  independent_families : iIndepFun (fun k ω => (mark k ω, family k ω)) P
  /-- The arrival times are independent of the whole family sequence. -/
  independent_arrivals : IndepFun (fun ω k => immigration.epoch k ω)
    (fun ω k => (mark k ω, family k ω)) P
  /-- The living-cell sets are finite at every nonnegative observation age. -/
  nonexplosion : ∀ᵐ ω ∂P, ∀ k t, 0 ≤ t → (liveCells (family k ω) t).Finite

variable (M : Model Ω Ξ P)

/-- Read a repertoire from its random founders and their age-based genealogies. The count
is extended by zero at negative calendar times.

Source: Hyrien and Yanev, [PMC11161549, equation (9) and §5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def path (ω : Ω) : Repertoire :=
  ⟨fun t => if 0 ≤ t then M.immigration.arrivals t.toNNReal ω else 0,
    fun k => M.immigration.epoch k ω, fun k => liveCount (M.family k ω)⟩

/-- Assumption (A4) on each supercritical clone, with the positive deterministic constant
`c` absorbed into the random limit `W`. Extinction means eventual zero live count.

Source: Hyrien and Yanev, [PMC11161549, Assumption (A4) and §5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
def NormalizedLimits (a : Ξ → ℝ) (W : ℕ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ k, 0 < a (M.mark k ω) →
    0 ≤ W k ω ∧
    (W k ω = 0 ↔ ∀ᶠ t : ℝ in atTop, liveCount (M.family k ω) t = 0) ∧
    Tendsto (fun t => Real.exp (-(a (M.mark k ω) * t)) * (liveCount (M.family k ω) t : ℝ))
      atTop (𝓝 (W k ω))

/-- The slow relative growth condition of (A5), together with divergence of cumulative
intensity. Divergence is separate because (A5) alone also holds for bounded positive totals.

Source: Hyrien and Yanev, [PMC11161549, Proposition 3 and the infinite-arrival argument in §7.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
def SlowImmigration (r : ℝ → ℝ) : Prop :=
  Tendsto (cumulative r) atTop atTop ∧
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t ≥ 0, 0 < f t) ∧
      Tendsto (fun t => f t / t) atTop (𝓝 0) ∧
      Tendsto (fun t => cumulative r (t - f t) / cumulative r t) atTop (𝓝 1)

/-- A summable bound on the array of discounted census counts, uniform for all sufficiently
late times. This controls newly arriving or very young clones before they have approached
an individual clone limit.

Source: Hyrien and Yanev, [PMC11161549, proof of Proposition 3, passage to the scaled total](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The limit-exchange condition is made explicit here; the printed proof does not establish it. -/
def CensusTailBound (a : ℝ) : Prop := ∀ᵐ ω ∂P, ∃ B : ℕ → ℝ, Summable B ∧
  ∀ᶠ t : ℝ in atTop, ∀ k, |Real.exp (-(a * t)) * (count (path M ω) t k : ℝ)| ≤ B k

variable [IsProbabilityMeasure P]

/-- The common-rate abundance and composition conclusions of Proposition 3 with a justified
limit exchange. This target uses the displayed earlier-cohort indices of §5.1; the
Bhattacharyya coefficient includes its square root. Infinite immigration gives at least
two surviving founders almost surely, ruling out the single-founder Simpson limit of one.

Source: Hyrien and Yanev, [PMC11161549, Proposition 3, §5.1 and its §7.2 proof](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The late-census bound is stated because matching each clone limit and summability of the
limiting weights do not alone imply convergence of the whole census. -/
theorem_wanted homogeneous_composition (C : CloneParameters) (a : ℝ) (ha : 0 < a)
    (hC : ∀ᵐ e ∂(M.marks : Measure Ξ), M.parameters e = C) (hroot : IsGrowthRoot C a)
    (W : ℕ → Ω → ℝ) (hA4 : NormalizedLimits M (fun _ => a) W)
    (hArrival : SlowImmigration M.immigration.rate) (hTail : CensusTailBound M a) :
    ∀ᵐ ω ∂P,
      let R := path M ω
      let w := weight R a (fun k => W k ω)
      let S := ∑' k, w k
      Summable w ∧ 0 < S ∧
      (∀ k, Tendsto (fun t => share R t k) atTop (𝓝 (w k / S))) ∧
      (∑' k, w k ^ 2) / S ^ 2 ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (simpson R) atTop (𝓝 ((∑' k, w k ^ 2) / S ^ 2)) ∧
      ∀ δ ≥ 0,
        Tendsto (fun t => brayCurtis R t (t + δ)) atTop
          (𝓝 ((1 - Real.exp (-(a * δ))) / (1 + Real.exp (-(a * δ))))) ∧
        Tendsto (fun t => bhattacharyya R t (t + δ)) atTop (𝓝 1) ∧
        Tendsto (fun t => hellinger R t (t + δ)) atTop (𝓝 0) ∧
        Tendsto (fun t => similarity R t (t + δ)) atTop (𝓝 1)

/-- In the homogeneous model, the fraction of the cumulative immigration intensity
accounted for by living clones tends in probability to their survival probability.
For a fixed time lag the Jaccard distance of the living-clone sets tends in probability to
zero. Unlike convergence of shares, this controls the number of families, not their masses.

Source: Hyrien and Yanev, [PMC11161549, §5.1 clonal richness and proof of Proposition 3, (25)–(26)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The richness statement records the large-old-cohort calculation at lag zero. Conditional
on the arrival times, every old clone has age at least the growing cutoff. Its probability
of being alive but doomed is at most the probability of a finite extinction time above
that cutoff, uniformly over the cohort. Average this bound and use Markov's inequality,
not an exchange of limits with an expanding sum. The recent cohort is bounded using its
Poisson mean. Infinite immigration ensures the old cohort grows without bound. -/
theorem_wanted homogeneous_richness (C : CloneParameters) (a : ℝ) (ha : 0 < a)
    (hC : ∀ᵐ e ∂(M.marks : Measure Ξ), M.parameters e = C) (hroot : IsGrowthRoot C a)
    (W : ℕ → Ω → ℝ) (hA4 : NormalizedLimits M (fun _ => a) W)
    (hArrival : SlowImmigration M.immigration.rate) :
    TendstoInMeasure P
      (fun t ω => ((livingClones (path M ω) t).card : ℝ) / cumulative M.immigration.rate t)
      atTop (fun _ => 1 - extinctionProbability C.divide) ∧
    ∀ δ ≥ 0, TendstoInMeasure P (fun t ω => jaccard (path M ω) t (t + δ)) atTop (fun _ => 0)

/-- The lifetime law is given by a measurable, nonnegative density whose `δ`-th power
is integrable on the positive half-line.

Source: Hyrien and Yanev, [PMC11161549, Proposition 4, lifetime density condition](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
def HasLifetimeDensity (C : CloneParameters) (δ : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
    (C.lifetime : Measure ℝ) =
      (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (g x)) ∧
    IntegrableOn (fun x => g x ^ δ) (Ioi 0)

/-- Proposition 4: the share of every fixed clone vanishes under differential fitness, and
some later surviving clone with strictly larger positive rate eventually outgrows it.
The positive part of the rate distribution is nonatomic by absolute continuity; no ordering
of arrival times by fitness is assumed.

Source: Hyrien and Yanev, [PMC11161549, Proposition 4 and §7.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The share ratio uses an eventually positive comparison share. For each rational threshold
with a positive upper tail, use independent trials of the joint event of a larger positive
rate and survival, which has positive probability by conditional survival. Take these
countably many almost-sure conclusions before choosing a threshold above the focal rate.
This does not assume independence of comparisons with the same random rate or of limits
selected by random records. For a nonpositive focal rate the embedded binary tree goes
extinct and is finite; (A4) is used only for supercritical clones. -/
theorem_wanted heterogeneous_replacement (a : Ξ → ℝ) (ha : Measurable a)
    (hroot : ∀ᵐ e ∂(M.marks : Measure Ξ), IsGrowthRoot (M.parameters e) (a e))
    (W : ℕ → Ω → ℝ) (hA4 : NormalizedLimits M a W)
    (hArrival : Tendsto (cumulative M.immigration.rate) atTop atTop)
    (hPos : 0 < (Measure.map a (M.marks : Measure Ξ)) (Ioi 0))
    (hAC : (Measure.map a (M.marks : Measure Ξ)).restrict (Ioi 0) ≪ volume)
    (δ : ℝ) (hδ : 1 < δ)
    (hDensity : ∀ᵐ e ∂(M.marks : Measure Ξ), HasLifetimeDensity (M.parameters e) δ) :
    ∀ᵐ ω ∂P, ∀ k,
      Tendsto (fun t => share (path M ω) t k) atTop (𝓝 0) ∧
      ∃ j > k, M.immigration.epoch j ω ≠ ⊤ ∧ max 0 (a (M.mark k ω)) < a (M.mark j ω) ∧
        0 < W j ω ∧ (∀ᶠ t in atTop, 0 < count (path M ω) t j) ∧
        Tendsto (fun t => share (path M ω) t k / share (path M ω) t j) atTop (𝓝 0)

end WantedExt.Biology.ClonalDominance
