/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace WantedExt.Biology.GenealogicalDivergenceIndexWanted

/-- The genealogical divergence index of a topology probability `P₁`, defined by
`gdi P₁ = (3 * P₁ - 1) / 2` (Eq. 6).
Source: Leaché, Zhu, Rannala and Yang (2019), Eq. 6, doi:10.1093/sysbio/syy051. -/
noncomputable def gdi (P₁ : ℝ) : ℝ := (3 * P₁ - 1) / 2

/-- The pair of samples from population `A`, with labels `0 = a₁`, `1 = a₂`, `2 = b`. -/
def pairA : LineagePair 3 := ⟨{0, 1}, by decide⟩

/-- The topology `((a₁,a₂),b)` in the no-migration two-population coalescent: the two
`A` lineages coalesce before the split, or reach the ancestor and merge there first. -/
def noMigrationTopology {Ω : Type*} (T : Ω → ℝ) (firstPair : Ω → LineagePair 3)
    (τAB : ℝ) : Set Ω :=
  {ω | T ω < τAB} ∪ ({ω | τAB ≤ T ω} ∩ {ω | firstPair ω = pairA})

/-- **Bounds on the genealogical divergence index and its no-migration value.**
For any measurable topology event on a probability
space, its probability `P₁` lies in `[0,1]` and `gdi P₁` lies in `[-1/2,1]`. These are general
bounds; they assert no attainability under a migration model.

For the no-migration multispecies coalescent, sample `a₁,a₂` from population `A` and `b` from
population `B`. The split time `τAB ≥ 0` is in expected mutations per site and
`θA = 4 N_A μ_mut > 0`. The within-`A` coalescence time `T` has exponential rate `2 / θA` in
these units. Independently, the first ancestral coalescing pair is uniform over the three
unordered pairs of sample labels. These laws and measurable random variables specify the
clock and random-joining model; the topology event is `noMigrationTopology T firstPair τAB`.

The probability of surviving to the split is `exp (-2 * τAB / θA)`, and coalescence exactly
at the split has probability zero. Thus Eq. 7 gives
`P₁ = 1 - (2/3) * exp (-2 * τAB / θA)` and `gdi P₁ = 1 - exp (-2 * τAB / θA)`, with
`P₁ ∈ [1/3,1]` and `gdi P₁ ∈ [0,1]`. Probability normalization and measurability are explicit.
The species-delimitation thresholds and the 21-state migration computation are contextual.

Source: A. D. Leaché, T. Zhu, B. Rannala and Z. Yang, "The spectre of too many species",
Systematic Biology 68(1) (2019), 168–181, "Heuristic Species Delimitation", Eqs. 5–7,
https://doi.org/10.1093/sysbio/syy051. -/
theorem_wanted gdi_coalescent_spec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    (∀ (topology : Set Ω), MeasurableSet topology →
      μ.real topology ∈ Set.Icc (0 : ℝ) 1 ∧
      gdi (μ.real topology) ∈ Set.Icc (-(1 / 2 : ℝ)) 1) ∧
    (∀ (τAB θA : ℝ) (hτAB : 0 ≤ τAB) (hθA : 0 < θA)
      (T : Ω → ℝ) (firstPair : Ω → LineagePair 3)
      (hT : Measurable T) (hFirstPair : Measurable firstPair)
      (hTimeLaw : HasLaw T (expMeasure (2 / θA)) μ)
      (hPairLaw : HasLaw firstPair (uniformOn (Set.univ : Set (LineagePair 3))) μ)
      (hIndependent : IndepFun T firstPair μ),
      μ.real {ω | τAB ≤ T ω} = Real.exp (-2 * τAB / θA) ∧
      μ.real {ω | T ω = τAB} = 0 ∧
      (let P₁ := μ.real (noMigrationTopology T firstPair τAB)
       P₁ = 1 - (2 / 3 : ℝ) * Real.exp (-2 * τAB / θA) ∧
       gdi P₁ = 1 - Real.exp (-2 * τAB / θA) ∧
       P₁ ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
       gdi P₁ ∈ Set.Icc (0 : ℝ) 1))

end WantedExt.Biology.GenealogicalDivergenceIndexWanted
