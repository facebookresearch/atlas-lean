/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.NestedKingman

/-!
# Tests for the nested Kingman coalescent

Concrete states: two species carrying `2` and `3` gene lineages (total rate `1 + 4c`, the jumps
to one species with `5` lineages, to `{1, 3}` and to `{2, 2}`, and the probability `1 / (1 + 4c)`
that the species merge first), absorbing states (one species with one lineage, no species), the
rescaled empirical measure of a concrete state, the state built from counts, and the law of the
number of species under the i.i.d. initial law. The path stays at its starting state before its
first jump. For `IsInfinitePopulation`: a process that keeps one species is not an ∞-population
nested Kingman coalescent on a probability space, every such process has at least as many gene
lineages as species, and the zero measure is a boundary case where every field holds.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.NestedKingman

open Domains.Biology.PopulationGenetics.Coalescent.NestedKingman
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

/-- Two species carrying `2` and `3` gene lineages leave their state at rate
`1 + c (1 + 3) = 1 + 4c`: one pair of species, and `1 + 3` pairs of gene lineages. -/
example (c : ℝ≥0) : totalRate c ⟨{2, 3}⟩ = 1 + 4 * c := by
  rw [totalRate_eq]
  simp [State.speciesCount]
  norm_num [Nat.choose]
  ring

/-- The transitions of the state `{2, 3}`: a gene-lineage merger in each species, at rates `c`
(leaving `{3, 1}`) and `3c` (leaving `{2, 2}`), and the merger of the two species into one
carrying `5` gene lineages, at rate `1`. -/
example (c : ℝ≥0) :
    transitions c ⟨{2, 3}⟩ = {(⟨{3, 1}⟩, c), (⟨{5}⟩, 1), (⟨{2, 2}⟩, 3 * c)} := by
  simp [transitions, State.speciesCount, Multiset.powersetCard_one, mergerRate_dirac_zero,
    totalMergerRate_dirac_zero]
  norm_num [Nat.choose, mul_comm]

/-- From `{2, 3}`, the two species merge into one carrying `5` gene lineages at rate `1`. -/
example (c : ℝ≥0) : jumpRate c ⟨{2, 3}⟩ ⟨{5}⟩ = 1 := by
  have h₁ : (3 ::ₘ {1} : Multiset ℕ) ≠ {5} := by decide
  have h₂ : (2 ::ₘ {2} : Multiset ℕ) ≠ {5} := by decide
  simp [jumpRate, transitions, State.speciesCount, Multiset.powersetCard_one,
    mergerRate_dirac_zero, h₁, h₂]

/-- One species with one gene lineage is absorbing: no transition has a positive rate, and the
jump law keeps the state. -/
example (c : ℝ≥0) : totalRate c ⟨{1}⟩ = 0 ∧ jumpPMF c ⟨{1}⟩ = PMF.pure ⟨{1}⟩ := by
  have h : totalRate c ⟨{1}⟩ = 0 := by
    rw [totalRate_eq]
    simp [State.speciesCount]
  exact ⟨h, jumpPMF_of_totalRate_eq_zero c h⟩

/-- With no species, nothing happens. -/
example (c : ℝ≥0) : totalRate c ⟨0⟩ = 0 := by
  rw [totalRate_eq]
  simp [State.speciesCount]

/-- Away from absorbing states, the jump law is the normalized jump rate: from `{2, 3}` the two
species merge first with probability `1 / (1 + 4c)`. -/
example (c : ℝ≥0) : jumpPMF c ⟨{2, 3}⟩ ⟨{5}⟩ = ((1 + 4 * c : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have hT : totalRate c ⟨{2, 3}⟩ = 1 + 4 * c := by
    rw [totalRate_eq]
    simp [State.speciesCount]
    norm_num [Nat.choose]
    ring
  have hJ : jumpRate c ⟨{2, 3}⟩ ⟨{5}⟩ = 1 := by
    have h₁ : (3 ::ₘ {1} : Multiset ℕ) ≠ {5} := by decide
    have h₂ : (2 ::ₘ {2} : Multiset ℕ) ≠ {5} := by decide
    simp [jumpRate, transitions, State.speciesCount, Multiset.powersetCard_one,
      mergerRate_dirac_zero, h₁, h₂]
  have h : totalRate c ⟨{2, 3}⟩ ≠ 0 := by
    rw [hT]
    exact (by positivity : (0 : ℝ≥0) < 1 + 4 * c).ne'
  rw [jumpPMF_apply c h, hJ, hT, one_div]

/-- The holding rate is positive, also at an absorbing state. -/
example (c : ℝ≥0) : 0 < holdRate c ⟨{1}⟩ := holdRate_pos c _

/-- Before its first jump, at a time `s` with `0 ≤ s < (ω 0).2 / holdRate c x` (the first clock
divided by the holding rate), the path is still at its starting state `x`. -/
private theorem path_eq_of_lt_first (c : ℝ≥0) (x : State) (ω : ℕ → (State → State) × ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hlt : s < (ω 0).2 / holdRate c x) : path c x ω s = x := by
  have h1 : JumpHold.jumpTime (holdRate c) x ω 1 = (ω 0).2 / holdRate c x := by
    simp [JumpHold.jumpTime, JumpHold.holdingTime, ProbabilityTheory.ctmcJumpChain]
  rw [path, ← JumpHold.stateAt_eq_path hs (h1 ▸ hlt)]
  simp [JumpHold.stateAt, hlt]

/-- In particular, when the first clock is positive the path starts at `x`. -/
example (c : ℝ≥0) (x : State) (ω : ℕ → (State → State) × ℝ) (hω : 0 < (ω 0).2) :
    path c x ω 0 = x :=
  path_eq_of_lt_first c x ω le_rfl (div_pos hω (holdRate_pos c x))

/-- The rescaled empirical measure of two species carrying `2` and `4` gene lineages, divided by
`n = 2`, is `(δ_1 + δ_2) / 2`. -/
example : scaledEmpiricalMeasure 2 ⟨{2, 4}⟩ =
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac 2) := by
  simp [scaledEmpiricalMeasure, State.speciesCount]
  norm_num

/-- With at least one species, the rescaled empirical measure is a probability measure. -/
example (n : ℕ) : IsProbabilityMeasure (scaledEmpiricalMeasure n ⟨{2, 4}⟩) :=
  isProbabilityMeasure_scaledEmpiricalMeasure n (by simp [State.speciesCount])

/-- `ofCounts s a` lists `a 0, …, a (s - 1)`. -/
example : ofCounts 3 (fun i => i + 1) = ⟨{1, 2, 3}⟩ := by
  simp [ofCounts, List.ofFn_succ]
  rfl

/-- `ofCounts` has `s` species. -/
example (s : ℕ) (a : ℕ → ℕ) : (ofCounts s a).speciesCount = s := by
  simp [ofCounts, State.speciesCount]

/-- Under the i.i.d. initial law, the number of species has law `σ`, whatever the law `ξ` of
the numbers of gene lineages. -/
example (σ ξ : ProbabilityMeasure ℕ) :
    (iidInitialLaw σ ξ).map State.speciesCount = (σ : Measure ℕ) := by
  rw [iidInitialLaw, Measure.map_map (measurable_of_countable _) measurable_ofCounts]
  have h : (State.speciesCount ∘ fun p : ℕ × (ℕ → ℕ) => ofCounts p.1 p.2) = Prod.fst := by
    funext p; simp [ofCounts, State.speciesCount]
  rw [h, Measure.map_fst_prod]
  simp

/-! ### ∞-population nested Kingman coalescents -/

/-- A process that keeps one species carrying one gene lineage does not come down from infinity:
on a probability space it is not an ∞-population nested Kingman coalescent, as its number of
species does not tend to `∞` as `t ↓ 0` (the field `tendsto` fails). -/
example (c : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬IsInfinitePopulation c P fun _ _ => ⟨{1}⟩ := by
  intro h
  obtain ⟨ω, hω⟩ := h.tendsto.exists
  simp only [State.speciesCount, Multiset.card_singleton] at hω
  exact not_tendsto_const_atTop 1 (𝓝[>] (0 : ℝ)) hω

/-- In an ∞-population nested Kingman coalescent every species carries at least one gene
lineage (the field `pos`), so for every `t > 0`, almost surely there are at least as many gene
lineages as species. -/
example (c : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → State)
    (h : IsInfinitePopulation c P X) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (X t ω).speciesCount ≤ (X t ω).geneCount := by
  filter_upwards [h.pos t ht] with ω hω
  simpa [State.speciesCount, State.geneCount] using Multiset.card_nsmul_le_sum (a := 1) hω

/-- Boundary case: for the zero measure every field holds, here for a process that keeps one
species, which is why the statements that use `IsInfinitePopulation` take `P` to be a
probability measure. -/
example (c : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] :
    IsInfinitePopulation c (0 : Measure Ω) fun _ _ => ⟨{1}⟩ where
  measurable _ _ := measurable_const
  cadlag := by simp
  markov _ _ _ _ _ := by simp
  pos _ _ := by simp
  tendsto := by simp

end DomainsTest.Biology.PopulationGenetics.Coalescent.NestedKingman
