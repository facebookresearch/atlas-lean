/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.IntegralMinCostFlow
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the maximum-flow specialization

This module tests
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.maximumFlow_specialization`
on a network with three vertices and four arcs, source `0` and sink `1`, and
maximum flow value `3`, and on a parallel-arc network with two vertices and two
`0 → 1` arcs of capacities `2` and `3`. The fixtures are
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.tail3`,
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.head3`,
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.cap3`,
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.flow3`,
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.augFlow3`,
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.tailP`,
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.headP`,
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.capP`, and
`MathlibExtTest.ComputerScience.IntegralMinCostFlow.denseP`.
It checks the integral instance, the aggregation correspondence, the augmented
feasible flows, the cost formula, the optimal value `-3`, and the minimum-cost
flow, derives the maximum-flow corollary, and checks the parallel-arc lift:
aggregated capacity `5`, a bounded edge lift of a dense flow of value `4`, and
its flow value.

## Main results

* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.integralInstance_test3`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.feasibleAggregate_test3`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.flowValue_test3`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.feasibleAugmented_test3`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.cost_test3`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.flowValue_le_three`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.maxFlow_test3`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.optimalValue_test3`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.minimumCostFlow_test3`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.parallelCapacity_testP`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.parallelLift_testP`
* `MathlibExtTest.ComputerScience.IntegralMinCostFlow.parallelValue_testP`
-/

open Matrix
open MathlibExt.Combinatorics.Graph.IntegralMinCostFlow
open MathlibExt.Combinatorics.Graph.ArcNetwork
open EndpointMapMultigraph

namespace MathlibExtTest.ComputerScience.IntegralMinCostFlow

/-- Tails of the test network: arcs `0 → 2`, `2 → 1`, `0 → 1`, `1 → 2`. -/
def tail3 : Fin 4 → Fin 3 := ![0, 2, 0, 1]

/-- Heads of the test network. -/
def head3 : Fin 4 → Fin 3 := ![2, 1, 1, 2]

/-- Integer capacities `2, 3, 1, 5` of the test network. -/
def cap3 : Fin 4 → ℤ := ![2, 3, 1, 5]

/-- The test edge flow `2, 2, 1, 0` of value `3`. -/
def flow3 : Fin 4 → ℝ := ![2, 2, 1, 0]

/-- The test augmented flow: return flow `3` on top of `flow3`. -/
def augFlow3 : Option (Fin 4) → ℝ := fun e => e.elim 3 flow3

/-- Tails of the parallel-arc network: two `0 → 1` arcs. -/
def tailP : Fin 2 → Fin 2 := ![0, 0]

/-- Heads of the parallel-arc network. -/
def headP : Fin 2 → Fin 2 := ![1, 1]

/-- Integer capacities `2, 3` of the parallel-arc network. -/
def capP : Fin 2 → ℤ := ![2, 3]

/-- A dense flow of value `4` on the parallel-arc network. -/
def denseP : Fin 2 → Fin 2 → ℝ := ![![0, 4], ![0, 0]]

/-- The test source and sink differ. -/
private theorem hst3 : (0 : Fin 3) ≠ 1 := by decide

/-- The test network has fewer vertices than arcs. -/
private theorem hm3 : Fintype.card (Fin 3) ≤ Fintype.card (Fin 4) := by
  norm_num [Fintype.card_fin]

/-- The test capacity bound. -/
private theorem hU3 : (1 : ℤ) ≤ 5 := by decide

/-- The test capacities lie between `1` and `5`. -/
private theorem hcap3 : ∀ e : Fin 4, 1 ≤ cap3 e ∧ cap3 e ≤ 5 := by decide

/-- The specialization applied to the test network. -/
private theorem spec3 :
    IsIntegralInstance (0 : Fin 3 → ℤ) (0 : Option (Fin 4) → ℤ) (withReturnCapacity cap3 5)
      returnCost ((Fintype.card (Fin 4) : ℤ) * 5) 1 ∧
    (∀ g : Fin 3 → Fin 3 → ℝ,
      MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
        (aggregate tail3 head3 (fun e => ((cap3 e : ℤ) : ℝ))) 0 1 g ↔
        ∃ f : Fin 4 → ℝ, IsEdgeSTFlow tail3 head3 cap3 0 1 f ∧
          aggregate tail3 head3 f = g) ∧
    (∀ f : Option (Fin 4) → ℝ,
      IsFeasibleFlow (withReturnTail tail3 1) (withReturnHead head3 0) 0 0
          (withReturnCapacity cap3 5) f ↔
        IsEdgeSTFlow tail3 head3 cap3 0 1 (fun e => f (some e)) ∧ 0 ≤ f none ∧
          f none = MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue 0
            (aggregate tail3 head3 (fun e => f (some e)))) ∧
    (∀ f : Option (Fin 4) → ℝ, cost returnCost f = -f none) ∧
    (∀ F : ℝ,
      IsOptimalValue (withReturnTail tail3 1) (withReturnHead head3 0) 0 0
          (withReturnCapacity cap3 5) returnCost F ↔
        IsGreatest {r | ∃ g : Fin 3 → Fin 3 → ℝ,
          MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
            (aggregate tail3 head3 (fun e => ((cap3 e : ℤ) : ℝ))) 0 1 g ∧
            MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue 0 g = r} (-F)) ∧
    (∀ f : Option (Fin 4) → ℝ,
      IsMinimumCostFlow (withReturnTail tail3 1) (withReturnHead head3 0) 0 0
          (withReturnCapacity cap3 5) returnCost f ↔
        IsFeasibleFlow (withReturnTail tail3 1) (withReturnHead head3 0) 0 0
            (withReturnCapacity cap3 5) f ∧
          ∀ g : Fin 3 → Fin 3 → ℝ,
            MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
              (aggregate tail3 head3 (fun e => ((cap3 e : ℤ) : ℝ))) 0 1 g →
              MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue 0 g ≤ f none) :=
  maximumFlow_specialization tail3 head3 cap3 5 0 1 hst3 hm3 hU3 hcap3

/-- The two incidence matrices of the test network agree. -/
private theorem bridge3 : orientedIncidence head3 tail3 = incidenceMatrix tail3 head3 := by
  funext v e
  rfl

/-- The test edge flow is an `s`-`t` flow. -/
private theorem edgeST3 : IsEdgeSTFlow tail3 head3 cap3 0 1 flow3 := by
  refine ⟨?_, ?_⟩
  · intro e
    fin_cases e <;> norm_num [flow3, cap3]
  · intro v hvs hvt
    fin_cases v
    · exact (hvs rfl).elim
    · exact (hvt rfl).elim
    · change (orientedIncidence head3 tail3).mulVec flow3 2 = 0
      rw [bridge3, incidence_mulVec]
      have hin : (Finset.univ.filter (fun e : Fin 4 => head3 e = 2)) = {0, 3} := by decide
      have hout : (Finset.univ.filter (fun e : Fin 4 => tail3 e = 2)) = {1} := by decide
      rw [hin, hout]
      have h02 : (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
      rw [Finset.sum_insert h02, Finset.sum_singleton, Finset.sum_singleton]
      norm_num [flow3]

/-- The parallel-arc source and sink differ. -/
private theorem hstP : (0 : Fin 2) ≠ 1 := by decide

/-- The parallel-arc network has no more vertices than arcs. -/
private theorem hmP : Fintype.card (Fin 2) ≤ Fintype.card (Fin 2) :=
  le_rfl

/-- The parallel-arc capacity bound. -/
private theorem hUP : (1 : ℤ) ≤ 3 := by decide

/-- The parallel-arc capacities lie between `1` and `3`. -/
private theorem hcapP : ∀ e : Fin 2, 1 ≤ capP e ∧ capP e ≤ 3 := by decide

/-- Aggregated parallel capacity on `0 → 0` vanishes. -/
private theorem capP00 :
    aggregate tailP headP (fun e : Fin 2 => ((capP e : ℤ) : ℝ)) 0 0 = 0 := by
  simp only [aggregate]
  have hs : (Finset.univ.filter (fun e : Fin 2 => tailP e = 0 ∧ headP e = 0)) = ∅ := by
    decide
  rw [hs, Finset.sum_empty]

/-- Aggregated parallel capacity on `0 → 1` sums both arcs. -/
private theorem capP01 :
    aggregate tailP headP (fun e : Fin 2 => ((capP e : ℤ) : ℝ)) 0 1 = 5 := by
  simp only [aggregate]
  have hs : (Finset.univ.filter (fun e : Fin 2 => tailP e = 0 ∧ headP e = 1)) = {0, 1} := by
    decide
  rw [hs]
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_singleton]
  norm_num [capP]

/-- Aggregated parallel capacity on `1 → 0` vanishes. -/
private theorem capP10 :
    aggregate tailP headP (fun e : Fin 2 => ((capP e : ℤ) : ℝ)) 1 0 = 0 := by
  simp only [aggregate]
  have hs : (Finset.univ.filter (fun e : Fin 2 => tailP e = 1 ∧ headP e = 0)) = ∅ := by
    decide
  rw [hs, Finset.sum_empty]

/-- Aggregated parallel capacity on `1 → 1` vanishes. -/
private theorem capP11 :
    aggregate tailP headP (fun e : Fin 2 => ((capP e : ℤ) : ℝ)) 1 1 = 0 := by
  simp only [aggregate]
  have hs : (Finset.univ.filter (fun e : Fin 2 => tailP e = 1 ∧ headP e = 1)) = ∅ := by
    decide
  rw [hs, Finset.sum_empty]

/-- The dense parallel-arc flow is feasible. -/
private theorem denseFeasP :
    MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
      (aggregate tailP headP (fun e => ((capP e : ℤ) : ℝ))) 0 1 denseP := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> norm_num [denseP]
  · intro u v
    fin_cases u <;> fin_cases v
    · change denseP 0 0 ≤ aggregate tailP headP (fun e => ((capP e : ℤ) : ℝ)) 0 0
      rw [capP00]
      norm_num [denseP]
    · change denseP 0 1 ≤ aggregate tailP headP (fun e => ((capP e : ℤ) : ℝ)) 0 1
      rw [capP01]
      norm_num [denseP]
    · change denseP 1 0 ≤ aggregate tailP headP (fun e => ((capP e : ℤ) : ℝ)) 1 0
      rw [capP10]
      norm_num [denseP]
    · change denseP 1 1 ≤ aggregate tailP headP (fun e => ((capP e : ℤ) : ℝ)) 1 1
      rw [capP11]
      norm_num [denseP]
  · intro v hvs hvt
    fin_cases v
    · exact (hvs rfl).elim
    · exact (hvt rfl).elim

/-- The dense parallel-arc flow has value `4`. -/
private theorem denseValP :
    MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue 0 denseP = 4 := by
  simp only [MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue, Fin.sum_univ_two]
  norm_num [denseP]

/-- Test: the augmented test data form an integral instance. -/
theorem integralInstance_test3 :
    IsIntegralInstance (0 : Fin 3 → ℤ) (0 : Option (Fin 4) → ℤ) (withReturnCapacity cap3 5)
      returnCost ((Fintype.card (Fin 4) : ℤ) * 5) 1 :=
  spec3.1

/-- Test: the aggregate of the test edge flow is dense-feasible. -/
theorem feasibleAggregate_test3 :
    MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
      (aggregate tail3 head3 (fun e => ((cap3 e : ℤ) : ℝ))) 0 1
      (aggregate tail3 head3 flow3) :=
  (spec3.2.1 _).mpr ⟨flow3, edgeST3, rfl⟩

/-- Test: the test edge flow has flow value `3`. -/
theorem flowValue_test3 :
    MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue 0
      (aggregate tail3 head3 flow3) = 3 := by
  rw [flowValue_aggregate_eq_neg_mulVec, incidence_mulVec]
  have hin : (Finset.univ.filter (fun e : Fin 4 => head3 e = 0)) = ∅ := by decide
  have hout : (Finset.univ.filter (fun e : Fin 4 => tail3 e = 0)) = {0, 2} := by decide
  rw [hin, hout, Finset.sum_empty]
  have h02 : (0 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
  rw [Finset.sum_insert h02, Finset.sum_singleton]
  norm_num [flow3]

/-- Test: the augmented test flow is feasible with return flow `3`. -/
theorem feasibleAugmented_test3 :
    IsFeasibleFlow (withReturnTail tail3 1) (withReturnHead head3 0) 0 0
      (withReturnCapacity cap3 5) augFlow3 := by
  apply (spec3.2.2.1 _).mpr
  refine ⟨edgeST3, ?_, flowValue_test3.symm⟩
  change (0 : ℝ) ≤ 3
  norm_num

/-- Test: the augmented test flow has cost `-3`. -/
theorem cost_test3 : cost returnCost augFlow3 = -3 := by
  have h := spec3.2.2.2.1 augFlow3
  have hnone : augFlow3 none = (3 : ℝ) := rfl
  rw [hnone] at h
  exact h

/-- Test: every dense feasible flow has value at most `3`. -/
theorem flowValue_le_three (g : Fin 3 → Fin 3 → ℝ)
    (hg : MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
      (aggregate tail3 head3 (fun e => ((cap3 e : ℤ) : ℝ))) 0 1 g) :
    MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue 0 g ≤ 3 := by
  have hcutmem : MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsSTCut 0 1
      ({0} : Finset (Fin 3)) :=
    ⟨Finset.mem_singleton_self 0, by decide⟩
  have hle := MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue_le_cutCapacity _ 0 1 g
    hg {0} hcutmem
  have hcap : MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity
      (aggregate tail3 head3 (fun e => ((cap3 e : ℤ) : ℝ))) {0} = 3 := by
    rw [MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity_singleton]
    have hset : (Finset.univ \ {0} : Finset (Fin 3)) = {1, 2} := by decide
    rw [hset]
    have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    rw [Finset.sum_insert h12, Finset.sum_singleton]
    have cap01 : aggregate tail3 head3 (fun e : Fin 4 => ((cap3 e : ℤ) : ℝ)) 0 1 = 1 := by
      simp only [aggregate]
      have hs : (Finset.univ.filter (fun e : Fin 4 => tail3 e = 0 ∧ head3 e = 1)) = {2} := by
        decide
      rw [hs, Finset.sum_singleton]
      norm_num [cap3]
    have cap02 : aggregate tail3 head3 (fun e : Fin 4 => ((cap3 e : ℤ) : ℝ)) 0 2 = 2 := by
      simp only [aggregate]
      have hs : (Finset.univ.filter (fun e : Fin 4 => tail3 e = 0 ∧ head3 e = 2)) = {0} := by
        decide
      rw [hs, Finset.sum_singleton]
      norm_num [cap3]
    rw [cap01, cap02]
    norm_num
  rw [hcap] at hle
  exact hle

/-- Test: `3` is the maximum dense flow value. -/
theorem maxFlow_test3 :
    IsGreatest {r | ∃ g : Fin 3 → Fin 3 → ℝ,
      MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
        (aggregate tail3 head3 (fun e => ((cap3 e : ℤ) : ℝ))) 0 1 g ∧
        MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue 0 g = r} 3 := by
  refine ⟨⟨aggregate tail3 head3 flow3, feasibleAggregate_test3, flowValue_test3⟩, ?_⟩
  intro r hr
  obtain ⟨g, hg, hval⟩ := hr
  rw [← hval]
  exact flowValue_le_three g hg

/-- Test: `-3` is the optimal augmented value. -/
theorem optimalValue_test3 :
    IsOptimalValue (withReturnTail tail3 1) (withReturnHead head3 0) 0 0
      (withReturnCapacity cap3 5) returnCost (-3) :=
  (spec3.2.2.2.2.1 (-3)).mpr (by rw [neg_neg]; exact maxFlow_test3)

/-- Test: the augmented test flow is minimum-cost. -/
theorem minimumCostFlow_test3 :
    IsMinimumCostFlow (withReturnTail tail3 1) (withReturnHead head3 0) 0 0
      (withReturnCapacity cap3 5) returnCost augFlow3 :=
  (spec3.2.2.2.2.2 _).mpr ⟨feasibleAugmented_test3, flowValue_le_three⟩

/-- Test: parallel capacities aggregate to `5`. -/
theorem parallelCapacity_testP :
    aggregate tailP headP (fun e : Fin 2 => ((capP e : ℤ) : ℝ)) 0 1 = 5 :=
  capP01

/-- Test: a dense parallel-arc flow lifts to bounded edge flows. -/
theorem parallelLift_testP :
    ∃ f : Fin 2 → ℝ, IsEdgeSTFlow tailP headP capP 0 1 f ∧
      aggregate tailP headP f = denseP ∧ ∀ e, 0 ≤ f e ∧ f e ≤ (capP e : ℝ) := by
  obtain ⟨f, hf, hagg⟩ :=
    ((maximumFlow_specialization tailP headP capP 3 0 1 hstP hmP hUP hcapP).2.1 denseP).mp
      denseFeasP
  exact ⟨f, hf, hagg, hf.1⟩

/-- Test: the parallel-arc lift preserves the flow value `4`. -/
theorem parallelValue_testP :
    ∃ f : Fin 2 → ℝ, IsEdgeSTFlow tailP headP capP 0 1 f ∧
      aggregate tailP headP f = denseP ∧
      MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue 0
        (aggregate tailP headP f) = 4 := by
  obtain ⟨f, hf, hagg⟩ :=
    ((maximumFlow_specialization tailP headP capP 3 0 1 hstP hmP hUP hcapP).2.1 denseP).mp
      denseFeasP
  exact ⟨f, hf, hagg, by rw [hagg, denseValP]⟩

end MathlibExtTest.ComputerScience.IntegralMinCostFlow
