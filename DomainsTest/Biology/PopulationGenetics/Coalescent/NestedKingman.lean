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

Concrete states: two species carrying `2` and `3` gene lineages (total rate `1 + 4c`, and the
jumps to one species with `5` lineages, to `{1, 3}` and to `{2, 2}`), absorbing states (one
species with one lineage, no species), the rescaled empirical measure of a concrete state, the
state built from counts, and the law of the number of species under the i.i.d. initial law.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Biology.PopulationGenetics.Coalescent.NestedKingman

open MathlibExt.Biology.PopulationGenetics.Coalescent.NestedKingman
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent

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
example (c : ℝ≥0) :
    jumpPMF c ⟨{2, 3}⟩ ⟨{5}⟩ = jumpRate c ⟨{2, 3}⟩ ⟨{5}⟩ / totalRate c ⟨{2, 3}⟩ := by
  have h : totalRate c ⟨{2, 3}⟩ ≠ 0 := by
    rw [totalRate_eq]
    simp [State.speciesCount]
  exact jumpPMF_apply c h _

/-- The holding rate is positive, also at an absorbing state. -/
example (c : ℝ≥0) : 0 < holdRate c ⟨{1}⟩ := holdRate_pos c _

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

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.NestedKingman
