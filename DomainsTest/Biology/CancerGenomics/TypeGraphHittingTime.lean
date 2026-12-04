/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TypeGraphHittingTime
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for path weights and the target hitting time on a type graph

A three-type model on the complete acyclic graph `0 → 1`, `0 → 2`, `1 → 2` (two root-to-target
paths) with root rates `α = 2`, `β = 1`, an intermediate type of fitness `0`, a target of fitness
`1` and unit transition rates: its event rates and successors, paths, path weights, total weights
(`φ_2 = 2`), growth amplitudes, centring, approximation, changed seeding rates and standing
assumptions; explicit step sequences for the population and the hitting time; the function
of equation (4); the binomial–Erlang mixture; and the path-graph model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open Domains.Biology.CancerGenomics.TypeGraphHittingTime

open scoped NNReal ENNReal

namespace DomainsTest.Biology.CancerGenomics.TypeGraphHittingTime

/-- The complete acyclic graph on three types: `0 → 1`, `0 → 2`, `1 → 2`. -/
def G3 : Digraph (Fin 3) where
  Adj i j := i < j

instance : DecidableRel G3.Adj := fun i j => inferInstanceAs (Decidable (i < j))

/-- Root `0`, target `2`, division rates `(2, 1, 1)`, death rates `(1, 1, 0)`, unit transition
rates: `λ = 1`, `λ(1) = 0`, `λ(2) = 1`. -/
def M3 : Model (Fin 3) where
  graph := G3
  root := 0
  target := 2
  birth := ![2, 1, 1]
  death := ![1, 1, 0]
  trans := fun _ _ => 1

instance : DecidableRel M3.graph.Adj := inferInstanceAs (DecidableRel G3.Adj)

/-- The same rates with root death rate `2`, so that the root fitness is `0`. -/
def M3flat : Model (Fin 3) := { M3 with death := ![2, 1, 0] }

/-! ### Fitness and event rates -/

example : M3.rootFitness = 1 := by norm_num [Model.rootFitness, Model.fitness, M3]

example : M3.fitness 1 = 0 := by norm_num [Model.fitness, M3]

example : M3.fitness 1 ≠ M3.rootFitness := by
  norm_num [Model.rootFitness, Model.fitness, M3]

example (n : Fin 3 → ℕ) : M3.eventRate (Sum.inl 0) n = 2 * n 0 := by
  norm_num [Model.eventRate, M3]

example (n : Fin 3 → ℕ) : M3.eventRate (Sum.inr (Sum.inr (0, 1))) n = n 0 := by
  have h : G3.Adj 0 1 := by decide
  simp [Model.eventRate, M3, h]

/-- No transition along a non-edge. -/
example (n : Fin 3 → ℕ) : M3.eventRate (Sum.inr (Sum.inr (2, 0))) n = 0 := by
  have h : ¬ M3.graph.Adj 2 0 := by decide
  simp [Model.eventRate, h]

example : eventSucc (Sum.inl (0 : Fin 3)) ![3, 0, 0] = ![4, 0, 0] := by
  funext i
  fin_cases i <;> simp [eventSucc]

example : eventSucc (Sum.inr (Sum.inr ((0 : Fin 3), (2 : Fin 3)))) ![3, 0, 0] = ![3, 0, 1] := by
  funext i
  fin_cases i <;> simp [eventSucc]

/-- A death at a type with no cell leaves the population unchanged. -/
example : eventSucc (Sum.inr (Sum.inl (1 : Fin 3))) ![3, 0, 0] = ![3, 0, 0] := by
  funext i
  fin_cases i <;> simp [eventSucc]

/-! ### Paths and weights -/

example : [0, 1, 2] ∈ pathsBetween G3 0 2 := by
  rw [mem_pathsBetween]
  refine ⟨?_, by decide, rfl, rfl⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨by decide, by decide⟩

example : [0, 2] ∈ pathsBetween G3 0 2 := by
  rw [mem_pathsBetween]
  refine ⟨?_, by decide, rfl, rfl⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  decide

/-- A list against the edges is not a path. -/
example : [0, 2, 1] ∉ pathsBetween G3 0 1 := by
  rw [mem_pathsBetween]
  rintro ⟨h, -⟩
  simp only [List.isChain_cons_cons] at h
  exact absurd h.2.1 (by decide)

/-- A list with the wrong first vertex is not a path from the root. -/
example : [1, 2] ∉ pathsBetween G3 0 2 := by
  rw [mem_pathsBetween]
  rintro ⟨-, -, h, -⟩
  exact absurd h (by decide)

example : M3.tailWeight [1, 2] = 1 := by
  norm_num [Model.tailWeight, Model.rootFitness, Model.fitness, M3]

/-- A zero fitness cost gives the junk weight `0` (`x / 0 = 0`). -/
example : M3.tailWeight [0, 1] = 0 := by
  norm_num [Model.tailWeight, Model.rootFitness, Model.fitness, M3]

example : M3.pathWeight [0, 1, 2] = 1 := by
  norm_num [Model.pathWeight, Model.tailWeight, Model.rootFitness, Model.fitness, M3]

example : M3.pathWeight [0, 2] = 1 := by
  norm_num [Model.pathWeight, Model.tailWeight, M3]

example : M3.pathWeight [0] = 1 := rfl

/-- The weight of the direct path depends on the seeding rate into the target. -/
example : (M3.withSeeding fun _ => 3).pathWeight [0, 2] = 3 := by
  norm_num [Model.pathWeight, Model.tailWeight, Model.withSeeding, M3]

lemma G3_acyclic : G3.IsAcyclic := by
  have key : ∀ a b, Relation.TransGen G3.Adj a b → a < b := by
    intro a b h
    induction h with
    | single hab => exact hab
    | tail _ hbc ih => exact ih.trans hbc
  exact fun v hv => lt_irrefl _ (key v v hv)

lemma parents1 : M3.graph.parentsOf 1 = {0} := by
  ext x
  rw [Digraph.mem_parentsOf, Finset.mem_singleton]
  fin_cases x <;> decide

lemma parents2 : M3.graph.parentsOf 2 = {0, 1} := by
  ext x
  rw [Digraph.mem_parentsOf, Finset.mem_insert, Finset.mem_singleton]
  fin_cases x <;> decide

lemma totalWeight1 : M3.totalWeight 1 = 1 := by
  rw [M3.totalWeight_eq_sum_parents G3_acyclic (by decide), parents1, Finset.sum_singleton]
  norm_num [Model.growthAmplitude, M3]

lemma growthAmplitude1 : M3.growthAmplitude 1 = 1 := by
  have h : (1 : Fin 3) ≠ M3.root := by decide
  simp only [Model.growthAmplitude, h, ↓reduceIte, totalWeight1]
  norm_num [Model.rootFitness, Model.fitness, M3]

lemma totalWeight2 : M3.totalWeight 2 = 2 := by
  rw [M3.totalWeight_eq_sum_parents G3_acyclic (by decide), parents2,
    Finset.sum_insert (by decide), Finset.sum_singleton, growthAmplitude1]
  norm_num [Model.growthAmplitude, M3]

example : M3.totalWeight 0 = 1 := M3.totalWeight_root

example : M3.totalWeight 1 ≠ 2 := by rw [totalWeight1]; norm_num

example : M3.growthAmplitude 0 = 1 := by simp [Model.growthAmplitude, M3]

/-- At the target the fitness cost is `0`, so the amplitude is the junk value `0`. -/
example : M3.growthAmplitude 2 = 0 := by
  have h : (2 : Fin 3) ≠ M3.root := by decide
  simp only [Model.growthAmplitude, h, ↓reduceIte, totalWeight2]
  norm_num [Model.rootFitness, Model.fitness, M3]

lemma centring3 : M3.centring = Real.log (1 / 4) := by
  have ht : M3.target = 2 := rfl
  rw [Model.centring, ht, totalWeight2]
  norm_num [Model.rootFitness, Model.fitness, M3]

example : M3.centring < 0 := by
  rw [centring3]
  exact Real.log_neg (by norm_num) (by norm_num)

example : M3.approxSurvival 1 0 = 3 / 5 := by
  have ht : M3.target = 2 := rfl
  rw [Model.approxSurvival, ht, totalWeight2]
  norm_num [Model.rootFitness, Model.fitness, M3]

example (t : ℝ) : M3.approxSurvival 2 t = hittingLimit 2 1 2 (t - Real.log (1 / 4)) := by
  have hl : 0 < M3.rootFitness := by norm_num [Model.rootFitness, Model.fitness, M3]
  have hp : 0 < M3.totalWeight M3.target := by
    rw [show M3.target = 2 from rfl, totalWeight2]
    norm_num
  rw [M3.approxSurvival_eq_hittingLimit hl hp, centring3]
  norm_num [M3]

/-- The centring matters: at `t = 0` the approximation differs from the limit law. -/
example : M3.approxSurvival 1 0 ≠ hittingLimit 2 1 1 0 := by
  have ht : M3.target = 2 := rfl
  rw [Model.approxSurvival, ht, totalWeight2]
  norm_num [Model.rootFitness, Model.fitness, M3, hittingLimit]

/-! ### Changed seeding rates and assumptions -/

example : (M3.withSeeding fun _ => 0).trans 0 2 = 0 := by simp [Model.withSeeding, M3]

example : (M3.withSeeding fun _ => 0).trans 0 1 = 1 := by simp [Model.withSeeding, M3]

example : (M3.withSeeding fun _ => 3).totalWeight M3.target = 6 := by
  rw [M3.totalWeight_withSeeding_target G3_acyclic (by decide), show M3.target = 2 from rfl,
    parents2, Finset.sum_insert (by decide), Finset.sum_singleton, growthAmplitude1]
  norm_num [Model.growthAmplitude, M3]

/-- With zero seeding rates the target has total weight `0`. -/
example : (M3.withSeeding fun _ => 0).totalWeight M3.target = 0 := by
  rw [M3.totalWeight_withSeeding_target G3_acyclic (by decide)]
  simp

lemma assumptions3 : M3.Assumptions where
  acyclic := G3_acyclic
  root_ne_target := by decide
  rootFitness_pos := by norm_num [Model.rootFitness, Model.fitness, M3]
  fitness_lt := by
    intro x h0 h2
    fin_cases x
    · exact absurd rfl h0
    · norm_num [Model.rootFitness, Model.fitness, M3]
    · exact absurd rfl h2

example : ¬ M3flat.Assumptions := fun h => by
  have := h.rootFitness_pos
  norm_num [Model.rootFitness, Model.fitness, M3flat, M3] at this

/-! ### Population and hitting time on explicit step sequences -/

/-- Identity jump maps and unit clocks. -/
def ωid : ℕ → ((Fin 3 → ℕ) → Fin 3 → ℕ) × ℝ := fun _ => (id, 1)

/-- A first step to one target cell, then identity jump maps; unit clocks. -/
def ωhit : ℕ → ((Fin 3 → ℕ) → Fin 3 → ℕ) × ℝ :=
  fun j => if j = 0 then (fun _ => Pi.single 2 1, 1) else (id, 1)

example : M3.initialState 3 = ![3, 0, 0] := by
  funext i
  fin_cases i <;> simp [Model.initialState, M3]

/-- No target cell at the start. -/
example : M3.initialState 3 M3.target = 0 := by simp [Model.initialState, M3]

example : M3.population 3 ωid 0 = ![3, 0, 0] := by
  rw [M3.population_zero 3 (fun _ => zero_le_one) one_pos]
  funext i
  fin_cases i <;> simp [Model.initialState, M3]

private theorem stateAt_id (q : (Fin 3 → ℕ) → ℝ) :
    ∀ (n : ℕ) (x : Fin 3 → ℕ) (s : ℝ) (ω : ℕ → ((Fin 3 → ℕ) → Fin 3 → ℕ) × ℝ),
      (∀ j, (ω j).1 = id) → JumpHold.stateAt q n x s ω = x
  | 0, _, _, _, _ => rfl
  | n + 1, x, s, ω, h => by
      simp only [JumpHold.stateAt]
      split_ifs
      · rfl
      · rw [h 0]
        exact stateAt_id q n x _ _ fun j => h (1 + j)

lemma population_ωid (t : ℝ) : M3.population 0 ωid t = M3.initialState 0 := by
  simp only [Model.population, JumpHold.path]
  split_ifs
  · exact stateAt_id _ _ _ _ _ fun _ => rfl
  · rfl

/-- With no initial cell and identity jump maps the target is never populated. -/
example : M3.hittingTime 0 ωid = ⊤ := by
  refine iInf₂_eq_top.mpr fun t ht => absurd ht.2 ?_
  rw [population_ωid]
  simp [Model.initialState, M3]

lemma totalRate_zero : EventJumpHold.totalRate M3.eventRate 0 = 0 := by
  simp [EventJumpHold.totalRate, Model.eventRate]

/-- One step to one target cell after a unit clock: the target is first populated at time `1`. -/
example : M3.hittingTime 0 ωhit = 1 := by
  have hq := EventJumpHold.holdRate_pos M3.eventRate M3.eventRate_nonneg
  have hE : ∀ j, 0 ≤ (ωhit j).2 := fun j => by unfold ωhit; split_ifs <;> norm_num
  have h0 : M3.initialState 0 = 0 := by
    funext i
    simp [Model.initialState]
  have hT1 : JumpHold.jumpTime (EventJumpHold.holdRate M3.eventRate) (M3.initialState 0) ωhit 1
      = 1 := by
    simp only [JumpHold.jumpTime, sum_range_one, JumpHold.holdingTime, h0,
      ProbabilityTheory.ctmcJumpChain]
    rw [EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero _ _ totalRate_zero]
    simp [ωhit]
  have hT2 : 1 < JumpHold.jumpTime (EventJumpHold.holdRate M3.eventRate) (M3.initialState 0)
      ωhit 2 := by
    have h2 : JumpHold.jumpTime (EventJumpHold.holdRate M3.eventRate) (M3.initialState 0) ωhit 2
        = JumpHold.jumpTime (EventJumpHold.holdRate M3.eventRate) (M3.initialState 0) ωhit 1 +
          (ωhit 1).2 / EventJumpHold.holdRate M3.eventRate
            (ProbabilityTheory.ctmcJumpChain (M3.initialState 0) ωhit 1) := by
      simp [JumpHold.jumpTime, sum_range_succ, JumpHold.holdingTime]
    rw [h2, hT1]
    have : 0 < (ωhit 1).2 / EventJumpHold.holdRate M3.eventRate
        (ProbabilityTheory.ctmcJumpChain (M3.initialState 0) ωhit 1) :=
      div_pos (by simp [ωhit]) (hq _)
    linarith
  have hlt : ∀ t, 0 ≤ t → t < 1 → M3.population 0 ωhit t M3.target = 0 := by
    intro t ht0 ht1
    rw [Model.population, JumpHold.path_eq_ctmcJumpChain hq hE (k := 0)
      (by simp [JumpHold.jumpTime, ht0]) (by rw [hT1]; exact ht1)]
    simp [ProbabilityTheory.ctmcJumpChain, h0]
  have hat : M3.population 0 ωhit 1 M3.target = 1 := by
    rw [Model.population, JumpHold.path_eq_ctmcJumpChain hq hE (k := 1) hT1.le hT2]
    simp [ProbabilityTheory.ctmcJumpChain, ωhit, M3]
  refine le_antisymm ?_ ?_
  · refine (iInf₂_le 1 ⟨zero_le_one, ?_⟩).trans_eq ENNReal.ofReal_one
    rw [hat]
    exact one_pos
  · refine le_iInf₂ fun t ht => ?_
    by_cases h1 : t < 1
    · exact absurd ht.2 (by rw [hlt t ht.1 h1]; exact lt_irrefl 0)
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (not_lt.mp h1)

instance : IsProbabilityMeasure M3.inputMeasure := by
  unfold Model.inputMeasure
  infer_instance

example : M3.inputMeasure ≠ 0 := IsProbabilityMeasure.ne_zero _

/-! ### The hitting-time limit function -/

example : hittingLimit 2 1 1 0 = 3 / 4 := by norm_num [hittingLimit]

example : hittingLimit 1 0 1 0 = 1 / 2 := hittingLimit_zero_one_zero one_pos

/-- With root death the value at `t = 0` is not `1/2`. -/
example : hittingLimit 2 1 1 0 ≠ 1 / 2 := by norm_num [hittingLimit]

example (t : ℝ) : hittingLimit 2 1 0 t = 1 := by simp [hittingLimit]

example : hittingLimit 2 1 1 1 ≤ hittingLimit 2 1 1 0 :=
  hittingLimit_antitone (by norm_num) (by norm_num) 1 zero_le_one

example : Tendsto (hittingLimit 2 1 3) atTop (𝓝 ((1 / 2) ^ 3)) :=
  tendsto_hittingLimit_atTop (by norm_num) 3

example : Tendsto (hittingLimit 2 1 3) atBot (𝓝 1) :=
  tendsto_hittingLimit_atBot (by norm_num) (by norm_num) 3

/-! ### The binomial–Erlang mixture -/

lemma erlangMeasure_zero (r : ℝ) : erlangMeasure 0 r = Measure.dirac 0 := by
  have hm : Measurable fun x : Fin 0 → ℝ => ∑ i, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  ext s hs
  rw [erlangMeasure, Measure.pi_of_empty, Measure.map_apply hm hs,
    Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs]
  have hiff : ∀ y : Fin 0 → ℝ, y ∈ (fun x : Fin 0 → ℝ => ∑ i, x i) ⁻¹' s ↔ (0 : ℝ) ∈ s :=
    fun y => by rw [Set.mem_preimage, Fin.sum_univ_zero]
  simp only [Set.indicator, Pi.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((hiff _).mp h1) h2
  · exact absurd ((hiff _).mpr h2) h1
  · rfl

example (p r : ℝ) : binomialErlangMeasure 0 p r = Measure.dirac 0 := by
  simp [binomialErlangMeasure, erlangMeasure_zero]

example : IsProbabilityMeasure (binomialErlangMeasure 4 (1 / 2) 3) :=
  isProbabilityMeasure_binomialErlangMeasure 4 (by norm_num) (by norm_num) (by norm_num)

lemma erlangMeasure_one_singleton : erlangMeasure 1 1 {0} = 0 := by
  have hm : Measurable fun x : Fin 1 → ℝ => ∑ i, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  rw [erlangMeasure, Measure.map_apply hm (measurableSet_singleton 0)]
  have hs : (fun x : Fin 1 → ℝ => ∑ i, x i) ⁻¹' {0} = Set.univ.pi fun _ => {0} := by
    ext x
    simp [Fin.forall_fin_one]
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [hs, Measure.pi_pi]
  have : expMeasure 1 {0} = 0 := by
    unfold expMeasure
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  simp [this]

/-- With success probability `1` the mixture has no atom at `0`. -/
example : binomialErlangMeasure 1 1 1 {0} = 0 := by
  simp [binomialErlangMeasure, Finset.sum_range_succ, erlangMeasure_one_singleton]

/-! ### The path graph -/

example : (pathGraph 2).Adj 0 1 := by decide

example : ¬ (pathGraph 2).Adj 0 2 := by decide

/-- Division rates `(2, 1, 1, …)`. -/
def aP : ℕ → ℝ≥0 := fun i => if i = 0 then 2 else 1

/-- Death rates `(1, 1, 0, …)`. -/
def bP : ℕ → ℝ≥0 := fun i => if i ≤ 1 then 1 else 0

example : (pathModel 1 aP bP fun _ => 1).target = 2 := rfl

example : (pathModel 1 (fun _ => 2) (fun _ => 1) fun _ => 1).growthAmplitude 1 = 0 := by
  rw [Model.growthAmplitude_pathModel]
  norm_num

example : (pathModel 1 aP bP fun _ => 1).growthAmplitude 1 = 1 := by
  rw [Model.growthAmplitude_pathModel]
  norm_num [aP, bP]

example : (pathModel 1 aP bP fun _ => 1).totalWeight (Fin.last 2) = 1 := by
  rw [Model.totalWeight_pathModel_target]
  norm_num [aP, bP]

example : (pathModel 1 aP bP fun _ => 1).centring = Real.log (1 / 2) := by
  rw [Model.centring_pathModel 1 _ _ _ (by norm_num [aP, bP]) (fun j _ => one_pos)]
  · norm_num [aP, bP]
  · intro j h1 h2
    obtain rfl : j = 1 := by omega
    norm_num [aP, bP]

end DomainsTest.Biology.CancerGenomics.TypeGraphHittingTime
