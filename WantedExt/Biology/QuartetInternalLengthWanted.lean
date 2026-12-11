/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open MeasureTheory Filter Topology Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

namespace WantedExt.Biology.QuartetInternalLengthWanted

noncomputable section

/-- Sample space of one population started with `m` lineages: a ranked history of the `m`
lineages (the order in which pairs of lineages join), paired with holding times, one real
number for each `k = 2, …, m` (the time spent with `k` lineages). -/
abbrev PopulationSample (m : ℕ) := RankedHistory m × (Icc 2 m → ℝ)

def populationMeasure (m : ℕ) : Measure (PopulationSample m) :=
  (randomJoining m).prod (piMeasure m)

/-- Coalescent-unit time elapsed after the first `q` mergers in a population started with `m`
lineages: the sum, over `i < q`, of the holding time with `m - i` lineages clipped at `0`. -/
def elapsed {m : ℕ} (ω : PopulationSample m) (q : ℕ) : ℝ :=
  ∑ i ∈ range q, max 0 ((KingmanTimes.ofPi m).T (m - i) ω.2)

/-- Number of mergers among the `m` lineages of one population. For a population of finite
coalescent-unit length `t`, it counts the `i < m - 1` whose elapsed time after `i + 1`
mergers is at most `t`; for the root population, which runs until one lineage is left, it
is `m - 1`. -/
def mergerCount {m : ℕ} (t : Option ℝ) (ω : PopulationSample m) : ℕ :=
  match t with
  | none => m - 1
  | some t => #{i ∈ range (m - 1) | elapsed ω (i + 1) ≤ t}

/-- Duration of stretch `i` of one population started with `m` lineages, the period after its
`i`-th merger while `m - i` lineages remain. For a population of finite coalescent-unit
length `t`, the stretch is cut at `t`: for `i < m - 1` it is the part of that period
before `t`, and for `i ≥ m - 1` it is the time from the `i`-th merger to `t`, or `0` if
that is negative. For the root population it is the holding time with `m - i` lineages,
clipped at `0`, for `i < m - 1`, and `0` otherwise. -/
def stretchDuration {m : ℕ} (t : Option ℝ) (ω : PopulationSample m) (i : ℕ) : ℝ :=
  match t with
  | none => if i < m - 1 then max 0 ((KingmanTimes.ofPi m).T (m - i) ω.2) else 0
  | some t =>
      if i < m - 1 then max 0 (min t (elapsed ω (i + 1)) - elapsed ω i)
      else max 0 (t - elapsed ω i)

/-- The surviving lineages, all clusters seen, and accumulated SU internal-edge length. -/
structure PopulationState where
  lineages : List (Finset (Fin 4))
  clusters : Finset (Finset (Fin 4))
  internalLength : ℝ

/-- Runs one population from the state `s` with substitution rate `μ`, for coalescent-unit
length `t` (until one lineage is left for the root population): the lineages of `s` merge
in the sampled random-joining order, for each merger that happens within the population;
the clades formed are added to the clusters; and the internal length grows by `μ` times
the time spent by each lineage that carries exactly two of the four taxa. Each two-taxon
lineage contributes an internal edge; suppressing a balanced root adds the lengths of both
such lineages. -/
def runPopulation (t : Option ℝ) (μ : ℝ) (s : PopulationState)
    (ω : PopulationSample s.lineages.length) : PopulationState where
  lineages := mergeAlong s.lineages ω.1 (mergerCount t ω)
  clusters := s.clusters ∪ cladesAlong s.lineages ω.1 (mergerCount t ω)
  internalLength := s.internalLength + μ *
    ∑ i ∈ range s.lineages.length,
      ((mergeAlong s.lineages ω.1 i).filter (fun B => B.card = 2)).length *
        stretchDuration t ω i

/-- A single lineage enters an ancestral population without adding internal-edge length. -/
def addTaxon (a : Fin 4) (s : PopulationState) : PopulationState :=
  { s with lineages := s.lineages ++ [{a}], clusters := insert {a} s.clusters }

/-- MSC expectation on `(((0,1),2),3)`, with independent clocks in each population.
Only the root population has no finite stopping boundary. -/
def quartetExpectation (T₁ T₂ μ₁ μ₂ μ₃ : ℝ) (f : PopulationState → ℝ) : ℝ :=
  let initial : PopulationState := ⟨[{0}, {1}], {{0}, {1}}, 0⟩
  ∫ ω₁, let s₁ := addTaxon 2 (runPopulation (some T₁) μ₁ initial ω₁)
    ∫ ω₂, let s₂ := addTaxon 3 (runPopulation (some T₂) μ₂ s₁ ω₂)
      ∫ ω₃, f (runPopulation none μ₃ s₂ ω₃)
        ∂populationMeasure s₂.lineages.length
      ∂populationMeasure s₁.lineages.length
    ∂populationMeasure initial.lineages.length

def topologyProbability (T₁ T₂ : ℝ) (E : Finset (Finset (Fin 4)) → Prop) : ℝ := by
  classical
  exact quartetExpectation T₁ T₂ 0 0 0 (fun s => if E s.clusters then 1 else 0)

/-- Mean SU internal length of the quartet gene tree, conditional on the event `E` about its
clusters, under `quartetExpectation` with lengths `T₁, T₂` and rates `μ₁, μ₂, μ₃`: the
expectation of the internal length on `E`, divided by the probability of `E` (so `0` when
that probability is `0`). -/
def conditionalInternalMean (T₁ T₂ μ₁ μ₂ μ₃ : ℝ)
    (E : Finset (Finset (Fin 4)) → Prop) : ℝ := by
  classical
  exact quartetExpectation T₁ T₂ μ₁ μ₂ μ₃
    (fun s => if E s.clusters then s.internalLength else 0) / topologyProbability T₁ T₂ E

def discordant (G : Finset (Finset (Fin 4))) : Prop :=
  DisplaysSplit 0 2 G ∨ DisplaysSplit 0 3 G

def internalDifference (T₁ T₂ μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ (DisplaysSplit 0 1) -
    conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ discordant

/-- Coalescent-unit length estimate `δ / 2 + √(3δ(3δ + 4)) / 6` of the focal internal branch,
from the ratio `δ` of the observed matching-minus-discordant internal-length difference to
the observed mean discordant internal length (Tabatabaee, Zhang, Warnow and Mirarab 2023,
Equation (7), used there for `δ ≥ 0`). -/
def estimatedCU (δ : ℝ) : ℝ := δ / 2 + Real.sqrt (3 * δ * (3 * δ + 4)) / 6

/-- SU length estimate of the focal internal branch from the observed
matching-minus-discordant internal-length difference `observedDifference` and the observed
mean discordant internal length `observedDiscordant`: with `δ = observedDifference /
observedDiscordant`, it is `observedDiscordant * estimatedCU δ` when `δ ≥ 0` and the given
fallback value `ε` when `δ < 0`. -/
def estimatedSU (observedDifference observedDiscordant ε : ℝ) : ℝ :=
  let δ := observedDifference / observedDiscordant
  if δ < 0 then ε else observedDiscordant * estimatedCU δ

/-- **Matching-minus-discordant quartet internal length**, including its three focal-branch
limits and the local-clock estimator. All CU lengths and substitution rates are nonnegative.
Expectations are conditional on the unrooted split, pooling the two
discordant splits; by symmetry either discordant split has the same mean.

Here CU time uses effective gene-copy population size: the page's haploid `N` is the
coalescent modules' `M = 2N` for diploid individuals. Thus `T = τ / N`, `μ = ν N`, and
`t = μ T`, with pair-merger rate one and no additional factor of two.

The normalized identity concerns population expectations. Observed sample means are inputs
to the approximate estimator, not asserted to equal their population values. Its root is
nonnegative for `δ ≥ 0`, and strictly positive exactly for `δ > 0`; a negative observed
difference receives an arbitrary specified positive fallback.

Source: Y. Tabatabaee, C. Zhang, T. Warnow and S. Mirarab, "Phylogenomic branch length
estimation using quartets", Bioinformatics 39 (Supplement 1) (2023), i185–i193,
Sections 2.1–2.3, Theorem 1 and Equations (1), (5)–(7),
https://doi.org/10.1093/bioinformatics/btad221. -/
theorem_wanted internalDifference_eq (T₁ T₂ μ₁ μ₂ μ₃ : ℝ)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) :
    let focal := 3 * μ₁ * (T₁ + Real.exp (-T₁) - 1) / (3 - 2 * Real.exp (-T₁))
    (∀ (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E],
      topologyProbability T₁ T₂ E = geneTreeProb (caterpillar T₂ T₁) E) ∧
    (conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ (DisplaysSplit 0 2) =
      conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ discordant ∧
      conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ (DisplaysSplit 0 3) =
        conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ discordant) ∧
    internalDifference T₁ T₂ μ₁ μ₂ μ₃ =
      (3 * (Real.exp (-T₂) - Real.exp (-(3 * T₂))) * (1 - Real.exp (-T₁)) * (μ₂ - μ₃) +
        6 * μ₁ * (Real.exp (-T₁) - 1 + T₁)) / (2 * (3 - 2 * Real.exp (-T₁))) ∧
    Tendsto (fun u => internalDifference T₁ u μ₁ μ₂ μ₃) atTop (𝓝 focal) ∧
    Tendsto (fun u => internalDifference T₁ u μ₁ μ₂ μ₃)
      (𝓝[Set.Ici 0] 0) (𝓝 focal) ∧
    Tendsto (fun r => internalDifference T₁ T₂ μ₁ r μ₃)
      (𝓝[Set.Ici 0] μ₃) (𝓝 focal) ∧
    internalDifference T₁ 0 μ₁ μ₂ μ₃ = focal ∧
    internalDifference T₁ T₂ μ₁ μ₃ μ₃ = focal ∧
    conditionalInternalMean T₁ T₂ μ₁ μ₁ μ₁ discordant = μ₁ ∧
    (0 < μ₁ → internalDifference T₁ T₂ μ₁ μ₁ μ₁ /
      conditionalInternalMean T₁ T₂ μ₁ μ₁ μ₁ discordant =
        3 * (T₁ + Real.exp (-T₁) - 1) / (3 - 2 * Real.exp (-T₁))) ∧
    (∀ δ T : ℝ, 0 ≤ T →
      (δ = 3 * (T + 1 / (1 + T) - 1) / (3 - 2 / (1 + T)) ↔
        δ * (1 + 3 * T) = 3 * T ^ 2)) ∧
    (∀ δ : ℝ, 0 ≤ δ →
      0 ≤ estimatedCU δ ∧ (0 < estimatedCU δ ↔ 0 < δ) ∧
        ∀ T : ℝ, 0 ≤ T → (δ * (1 + 3 * T) = 3 * T ^ 2 ↔ T = estimatedCU δ)) ∧
    (∀ observedDifference observedDiscordant ε : ℝ,
      0 < observedDiscordant → 0 < ε →
      let δ := observedDifference / observedDiscordant
      (δ < 0 → estimatedSU observedDifference observedDiscordant ε = ε ∧
        0 < estimatedSU observedDifference observedDiscordant ε) ∧
      (0 ≤ δ → estimatedSU observedDifference observedDiscordant ε =
        observedDiscordant * estimatedCU δ))

end

end WantedExt.Biology.QuartetInternalLengthWanted
