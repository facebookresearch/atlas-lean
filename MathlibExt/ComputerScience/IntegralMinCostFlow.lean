/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integral minimum-cost flow setup and maximum-flow specialization

This module sets up integral minimum-cost flow instances with real flows and
specializes them to maximum flow through an appended return arc. The public
declarations are the instance and flow predicates
(`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsIntegralInstance`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsFeasibleFlow`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.cost`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsOptimalValue`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsMinimumCostFlow`), the
edge-flow and return-arc definitions
(`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsEdgeSTFlow`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.withReturnTail`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.withReturnHead`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.withReturnCapacity`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.returnCost`), and the
specialization theorem
(`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.maximumFlow_specialization`).
Private helpers identify the two incidence matrices
(`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.orientedIncidence_eq_incidenceMatrix`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.isEdgeSTFlow_iff_isArcFeasible`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.sum_orientedIncidence_mulVec_eq_zero`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.flowValue_aggregate_eq_neg_oriented`),
compute net inflow in the augmented network
(`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.augmented_mulVec`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.augmented_mulVec_away`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.augmented_mulVec_source`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.augmented_mulVec_sink`), and
prove each conjunct of the specialization
(`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.integralInstance_augmented`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.cost_returnCost`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.feasibleFlow_iff_exists_edgeST`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.feasibleFlow_augmented_iff`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.optimalValue_iff_isGreatest_flowValue`,
`MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.minimumCostFlow_iff`).

## Main results

* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsIntegralInstance`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsFeasibleFlow`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.cost`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsOptimalValue`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsMinimumCostFlow`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.IsEdgeSTFlow`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.withReturnTail`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.withReturnHead`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.withReturnCapacity`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.returnCost`
* `MathlibExt.Combinatorics.Graph.IntegralMinCostFlow.maximumFlow_specialization`

## References

* Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian Probst Gutenberg, and
  Sushant Sachdeva, *Maximum Flow and Minimum-Cost Flow in Almost-Linear Time*,
  FOCS (2022), arXiv:2203.00671.
* Jan van den Brand, Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian
  Probst Gutenberg, Sushant Sachdeva, Aaron Sidford, *A Deterministic Almost-Linear
  Time Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629.
-/

open scoped BigOperators
open Matrix

namespace MathlibExt.Combinatorics.Graph.IntegralMinCostFlow

/-- An integral minimum-cost flow instance: integer demands `d`, lower and upper capacities and
costs `c` on a network with at most as many vertices as arcs (`|V| ≤ |E|`), with total demand
`∑ d = 0`, `lower e ≤ upper e` on every arc, bounds `U ≥ 1` and `C ≥ 1`, capacities and demands
bounded in absolute value by `U` (`|lower e|, |upper e|, |d v| ≤ U`) and costs bounded by `C`
(`|c e| ≤ C`). -/
def IsIntegralInstance {V E : Type*} [Fintype V] [Fintype E]
    (d : V → ℤ) (lower upper c : E → ℤ) (U C : ℤ) : Prop :=
  Fintype.card V ≤ Fintype.card E ∧
    (∑ v, d v) = 0 ∧
    (∀ e, lower e ≤ upper e) ∧
    1 ≤ U ∧ 1 ≤ C ∧
    (∀ e, |lower e| ≤ U ∧ |upper e| ≤ U) ∧
    (∀ v, |d v| ≤ U) ∧ (∀ e, |c e| ≤ C)

/-- Real flows with the integer net inflows `d` and between the integer, possibly signed, lower and
upper capacities on every arc. -/
def IsFeasibleFlow {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (d : V → ℤ) (lower upper : E → ℤ) (f : E → ℝ) : Prop :=
  (EndpointMapMultigraph.orientedIncidence head tail).mulVec f = (fun v => (d v : ℝ)) ∧
    ∀ e, (lower e : ℝ) ≤ f e ∧ f e ≤ (upper e : ℝ)

/-- The linear objective `∑ c_e f_e`, with integer edge costs and real edge flows. -/
noncomputable def cost {E : Type*} [Fintype E] (c : E → ℤ) (f : E → ℝ) : ℝ :=
  dotProduct (fun e => (c e : ℝ)) f

/-- An attained least feasible cost; this predicate is false for an infeasible instance. -/
def IsOptimalValue {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (d : V → ℤ) (lower upper c : E → ℤ) (F : ℝ) : Prop :=
  IsLeast {r | ∃ f : E → ℝ, IsFeasibleFlow tail head d lower upper f ∧ cost c f = r} F

/-- A feasible real flow attaining the least feasible cost. -/
def IsMinimumCostFlow {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (d : V → ℤ) (lower upper c : E → ℤ) (f : E → ℝ) : Prop :=
  IsFeasibleFlow tail head d lower upper f ∧
    IsOptimalValue tail head d lower upper c (cost c f)

/-- Edge flows with `0 ≤ f_e ≤ cap_e` on every arc and zero net inflow at every vertex other than
the source and sink. -/
def IsEdgeSTFlow {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (cap : E → ℤ) (s t : V) (f : E → ℝ) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ (cap e : ℝ)) ∧
    ∀ v, v ≠ s → v ≠ t →
      (EndpointMapMultigraph.orientedIncidence head tail).mulVec f v = 0

/-- Tails of the network with an appended return arc: the return arc `none` has tail `t`, and every
original arc `some e` keeps its tail. -/
def withReturnTail {V E : Type*} (tail : E → V) (t : V) : Option E → V :=
  fun e => e.elim t tail

/-- Heads of the network with an appended return arc: the return arc `none` has head `s`, and every
original arc `some e` keeps its head. -/
def withReturnHead {V E : Type*} (head : E → V) (s : V) : Option E → V :=
  fun e => e.elim s head

/-- The original upper capacities, with upper capacity `m U` on the return arc, where `m` is the
number of arcs. -/
def withReturnCapacity {E : Type*} [Fintype E] (cap : E → ℤ) (U : ℤ) : Option E → ℤ :=
  fun e => e.elim ((Fintype.card E : ℤ) * U) cap

/-- Only the return arc has nonzero cost, namely `-1`. -/
def returnCost {E : Type*} : Option E → ℤ :=
  fun e => e.elim (-1) (fun _ => 0)

/-- `orientedIncidence head tail` is `ArcNetwork.incidenceMatrix tail head`: both send `(v, e)`
to `[head e = v] - [tail e = v]`. -/
private theorem orientedIncidence_eq_incidenceMatrix {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) :
    EndpointMapMultigraph.orientedIncidence head tail
      = ArcNetwork.incidenceMatrix tail head := by
  funext v e
  rfl

/-- Edge `s`-`t` flows are the arc-feasible flows for the cast capacities. -/
private theorem isEdgeSTFlow_iff_isArcFeasible {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (cap : E → ℤ) (s t : V) (f : E → ℝ) :
    IsEdgeSTFlow tail head cap s t f ↔
      ArcNetwork.IsArcFeasible tail head (fun e => (cap e : ℝ)) s t f := by
  simp only [IsEdgeSTFlow, ArcNetwork.IsArcFeasible, orientedIncidence_eq_incidenceMatrix]
  exact ⟨fun h => ⟨fun e => (h.1 e).1, fun e => (h.1 e).2, h.2⟩,
    fun h => ⟨fun e => ⟨h.1 e, h.2.1 e⟩, h.2.2⟩⟩

/-- The total net inflow of an `orientedIncidence` transfer vanishes. -/
private theorem sum_orientedIncidence_mulVec_eq_zero {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (F : E → ℝ) :
    ∑ v, (EndpointMapMultigraph.orientedIncidence head tail).mulVec F v = 0 := by
  rw [orientedIncidence_eq_incidenceMatrix]
  exact ArcNetwork.sum_incidenceMatrix_mulVec_eq_zero tail head F

/-- The dense flow value of an aggregate is minus the net inflow at the source. -/
private theorem flowValue_aggregate_eq_neg_oriented {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (f : E → ℝ) (s : V) :
    MaxFlowMinCutWanted.flowValue s (ArcNetwork.aggregate tail head f)
      = -((EndpointMapMultigraph.orientedIncidence head tail).mulVec f s) := by
  rw [orientedIncidence_eq_incidenceMatrix]
  exact ArcNetwork.flowValue_aggregate_eq_neg_mulVec tail head f s

/-- Net inflow in the augmented network: the original net inflow plus the return-arc
contribution. -/
private theorem augmented_mulVec {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (s t : V) (f : Option E → ℝ) (v : V) :
    (EndpointMapMultigraph.orientedIncidence (withReturnHead head s)
      (withReturnTail tail t)).mulVec f v
      = (EndpointMapMultigraph.orientedIncidence head tail).mulVec (fun e => f (some e)) v
        + (((if s = v then (1 : ℝ) else 0) - (if t = v then 1 else 0)) * f none) := by
  simp only [Matrix.mulVec_apply_eq_sum, Fintype.sum_option,
    EndpointMapMultigraph.orientedIncidence_apply, withReturnHead, withReturnTail,
    Option.elim_none, Option.elim_some]
  exact add_comm _ _

/-- Away from the source and sink, augmentation does not change net inflow. -/
private theorem augmented_mulVec_away {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (s t : V) (f : Option E → ℝ) (v : V) (hvs : v ≠ s)
    (hvt : v ≠ t) :
    (EndpointMapMultigraph.orientedIncidence (withReturnHead head s)
      (withReturnTail tail t)).mulVec f v
      = (EndpointMapMultigraph.orientedIncidence head tail).mulVec (fun e => f (some e)) v := by
  rw [augmented_mulVec tail head s t f v, ite_eq_right (Ne.symm hvs), ite_eq_right (Ne.symm hvt)]
  simp

/-- At the source, the return arc contributes its flow on top of the original net inflow. -/
private theorem augmented_mulVec_source {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (s t : V) (f : Option E → ℝ) (hst : s ≠ t) :
    (EndpointMapMultigraph.orientedIncidence (withReturnHead head s)
      (withReturnTail tail t)).mulVec f s
      = (EndpointMapMultigraph.orientedIncidence head tail).mulVec (fun e => f (some e)) s
        + f none := by
  rw [augmented_mulVec tail head s t f s, ite_eq_left rfl, ite_eq_right (Ne.symm hst)]
  ring

/-- At the sink, the return arc removes its flow from the original net inflow. -/
private theorem augmented_mulVec_sink {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (s t : V) (f : Option E → ℝ) (hst : s ≠ t) :
    (EndpointMapMultigraph.orientedIncidence (withReturnHead head s)
      (withReturnTail tail t)).mulVec f t
      = (EndpointMapMultigraph.orientedIncidence head tail).mulVec (fun e => f (some e)) t
        - f none := by
  rw [augmented_mulVec tail head s t f t, ite_eq_right hst, ite_eq_left rfl]
  ring

/-- The augmented network is an integral instance with bounds `m * U` and `1`. -/
private theorem integralInstance_augmented {V E : Type*} [Fintype V] [Fintype E]
    (cap : E → ℤ) (U : ℤ) (s t : V) (hst : s ≠ t)
    (hm : Fintype.card V ≤ Fintype.card E) (hU : 1 ≤ U)
    (hcap : ∀ e, 1 ≤ cap e ∧ cap e ≤ U) :
    IsIntegralInstance (0 : V → ℤ) (0 : Option E → ℤ) (withReturnCapacity cap U) returnCost
      ((Fintype.card E : ℤ) * U) 1 := by
  have h2V : 2 ≤ Fintype.card V := by
    have h := Fintype.one_lt_card_iff.mpr ⟨s, t, hst⟩
    omega
  have hcard1 : (1 : ℤ) ≤ (Fintype.card E : ℤ) := by
    have h1E : 1 ≤ Fintype.card E := by omega
    exact_mod_cast h1E
  have hmU1 : (1 : ℤ) ≤ (Fintype.card E : ℤ) * U :=
    one_le_mul_of_one_le_of_one_le hcard1 hU
  have hmU0 : (0 : ℤ) ≤ (Fintype.card E : ℤ) * U := le_trans zero_le_one hmU1
  refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · rw [Fintype.card_option]
    omega
  · simp
  · intro e
    cases e with
    | none =>
      simp only [Pi.zero_apply, withReturnCapacity, Option.elim_none]
      exact hmU0
    | some e =>
      simp only [Pi.zero_apply, withReturnCapacity, Option.elim_some]
      exact le_trans zero_le_one (hcap e).1
  · exact hmU1
  · intro e
    cases e with
    | none =>
      simp only [Pi.zero_apply, withReturnCapacity, Option.elim_none, abs_zero]
      exact ⟨hmU0, le_of_eq (abs_of_nonneg hmU0)⟩
    | some e =>
      have hcap1 : (1 : ℤ) ≤ cap e := (hcap e).1
      have hcapU : cap e ≤ U := (hcap e).2
      have habs : |cap e| = cap e := abs_of_nonneg (le_trans zero_le_one hcap1)
      have hUmU : U ≤ (Fintype.card E : ℤ) * U := by
        calc U = 1 * U := (one_mul U).symm
          _ ≤ (Fintype.card E : ℤ) * U := mul_le_mul_of_nonneg_right hcard1
            (le_trans zero_le_one hU)
      simp only [Pi.zero_apply, withReturnCapacity, Option.elim_some, abs_zero, habs]
      exact ⟨hmU0, le_trans hcapU hUmU⟩
  · intro v
    simp only [Pi.zero_apply, abs_zero]
    exact hmU0
  · intro e
    cases e with
    | none =>
      simp only [returnCost, Option.elim_none]
      decide
    | some e =>
      simp only [returnCost, Option.elim_some, abs_zero]
      exact zero_le_one

/-- The augmented objective is the negation of the return-arc flow. -/
private theorem cost_returnCost {E : Type*} [Fintype E] (f : Option E → ℝ) :
    cost returnCost f = -f none := by
  simp only [cost, dotProduct, Fintype.sum_option, returnCost, Option.elim_none,
    Option.elim_some, Int.cast_neg, Int.cast_one, Int.cast_zero]
  have h0 : (∑ e : E, (0 : ℝ) * f (some e)) = 0 := Finset.sum_eq_zero fun e _ => zero_mul _
  rw [h0, add_zero]
  ring

/-- Dense feasible flows are exactly the aggregates of edge `s`-`t` flows. -/
private theorem feasibleFlow_iff_exists_edgeST {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (cap : E → ℤ) (U : ℤ) (s t : V)
    (hcap : ∀ e, 1 ≤ cap e ∧ cap e ≤ U) (g : V → V → ℝ) :
    MaxFlowMinCutWanted.IsFeasibleFlow (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ)))
        s t g ↔
      ∃ f : E → ℝ, IsEdgeSTFlow tail head cap s t f ∧ ArcNetwork.aggregate tail head f = g := by
  have hcapnn : ∀ e : E, (0 : ℝ) ≤ (cap e : ℝ) := by
    intro e
    have h1 : (0 : ℤ) ≤ cap e := le_trans zero_le_one (hcap e).1
    exact_mod_cast h1
  constructor
  · intro hfeas
    refine ⟨ArcNetwork.proportionalLift tail head (fun e => (cap e : ℝ)) g, ?_, ?_⟩
    · rw [isEdgeSTFlow_iff_isArcFeasible]
      exact ArcNetwork.isArcFeasible_proportionalLift tail head _ hcapnn g s t hfeas
    · funext p q
      exact ArcNetwork.aggregate_proportionalLift tail head _ hcapnn g s t hfeas p q
  · rintro ⟨f, hf, rfl⟩
    rw [isEdgeSTFlow_iff_isArcFeasible] at hf
    exact ArcNetwork.isFeasibleFlow_aggregate tail head _ f s t hf

/-- For distinct source and sink, feasible augmented flows are exactly edge `s`-`t` flows
together with a nonnegative return flow equal to their flow value. -/
private theorem feasibleFlow_augmented_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (cap : E → ℤ) (U : ℤ) (s t : V)
    (f : Option E → ℝ) (hst : s ≠ t) (hcap : ∀ e, 1 ≤ cap e ∧ cap e ≤ U) :
    IsFeasibleFlow (withReturnTail tail t) (withReturnHead head s) 0 0 (withReturnCapacity cap U)
        f ↔
      IsEdgeSTFlow tail head cap s t (fun e => f (some e)) ∧ 0 ≤ f none ∧
        f none = MaxFlowMinCutWanted.flowValue s
          (ArcNetwork.aggregate tail head (fun e => f (some e))) := by
  have hcapnn : ∀ e : E, (0 : ℝ) ≤ (cap e : ℝ) := by
    intro e
    have h1 : (0 : ℤ) ≤ cap e := le_trans zero_le_one (hcap e).1
    exact_mod_cast h1
  have hcaple : ∀ e : E, (cap e : ℝ) ≤ (U : ℝ) := by
    intro e
    exact_mod_cast (hcap e).2
  constructor
  · intro hfeas
    obtain ⟨hcons, hbds⟩ := hfeas
    have hbds_some : ∀ e : E, (0 : ℝ) ≤ f (some e) ∧ f (some e) ≤ (cap e : ℝ) := by
      intro e
      have h := hbds (some e)
      simpa only [Pi.zero_apply, Int.cast_zero, withReturnCapacity, Option.elim_some] using h
    have hnn : (0 : ℝ) ≤ f none := by
      have h := (hbds none).1
      simpa only [Pi.zero_apply, Int.cast_zero] using h
    have haway : ∀ v, v ≠ s → v ≠ t →
        (EndpointMapMultigraph.orientedIncidence head tail).mulVec (fun e => f (some e)) v
          = 0 := by
      intro v hvs hvt
      have h := congrFun hcons v
      simp only [Pi.zero_apply, Int.cast_zero] at h
      rw [← augmented_mulVec_away tail head s t f v hvs hvt]
      exact h
    have hsrc : (EndpointMapMultigraph.orientedIncidence head tail).mulVec
        (fun e => f (some e)) s = -f none := by
      have h := congrFun hcons s
      simp only [Pi.zero_apply, Int.cast_zero] at h
      rw [augmented_mulVec_source tail head s t f hst] at h
      linarith
    have hval : f none = MaxFlowMinCutWanted.flowValue s
        (ArcNetwork.aggregate tail head (fun e => f (some e))) := by
      rw [flowValue_aggregate_eq_neg_oriented, hsrc, neg_neg]
    exact ⟨⟨hbds_some, haway⟩, hnn, hval⟩
  · intro h
    obtain ⟨hedge, hnn, hval⟩ := h
    obtain ⟨hbds_some, haway⟩ := hedge
    have hsrc : (EndpointMapMultigraph.orientedIncidence head tail).mulVec
        (fun e => f (some e)) s = -f none := by
      have h5 := flowValue_aggregate_eq_neg_oriented tail head (fun e => f (some e)) s
      linarith
    have hsum0 := sum_orientedIncidence_mulVec_eq_zero tail head (fun e => f (some e))
    have hsplit : (EndpointMapMultigraph.orientedIncidence head tail).mulVec
          (fun e => f (some e)) s +
        (EndpointMapMultigraph.orientedIncidence head tail).mulVec (fun e => f (some e)) t
        = 0 := by
      have hsub : ({s, t} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({s, t} : Finset V) →
          (EndpointMapMultigraph.orientedIncidence head tail).mulVec (fun e => f (some e)) v
            = 0 := by
        intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        exact haway v hv.1 hv.2
      have hss := Finset.sum_subset hsub hzero
      rw [Finset.sum_insert (fun h => hst (Finset.mem_singleton.mp h)),
        Finset.sum_singleton] at hss
      rw [hsum0] at hss
      exact hss
    have hsink : (EndpointMapMultigraph.orientedIncidence head tail).mulVec
        (fun e => f (some e)) t = f none := by
      linarith
    have hcons : (EndpointMapMultigraph.orientedIncidence (withReturnHead head s)
        (withReturnTail tail t)).mulVec f = (fun v => ((0 : V → ℤ) v : ℝ)) := by
      funext v
      simp only [Pi.zero_apply, Int.cast_zero]
      by_cases hvs : v = s
      · rw [hvs, augmented_mulVec_source tail head s t f hst, hsrc, neg_add_cancel]
      · by_cases hvt : v = t
        · rw [hvt, augmented_mulVec_sink tail head s t f hst, hsink, sub_self]
        · rw [augmented_mulVec_away tail head s t f v hvs hvt]
          exact haway v hvs hvt
    have hbds : ∀ e : Option E, ((0 : Option E → ℤ) e : ℝ) ≤ f e ∧
        f e ≤ ((withReturnCapacity cap U e : ℤ) : ℝ) := by
      intro e
      cases e with
      | none =>
        refine ⟨?_, ?_⟩
        · simpa only [Pi.zero_apply, Int.cast_zero] using hnn
        · simp only [withReturnCapacity, Option.elim_none]
          have hfeas : MaxFlowMinCutWanted.IsFeasibleFlow
              (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))) s t
              (ArcNetwork.aggregate tail head (fun e => f (some e))) := by
            have h : ArcNetwork.IsArcFeasible tail head (fun e => (cap e : ℝ)) s t
                (fun e => f (some e)) :=
              (isEdgeSTFlow_iff_isArcFeasible tail head cap s t _).mp ⟨hbds_some, haway⟩
            exact ArcNetwork.isFeasibleFlow_aggregate tail head _ _ s t h
          have hcutmem : MaxFlowMinCutWanted.IsSTCut s t ({s} : Finset V) :=
            ⟨Finset.mem_singleton_self s, fun h => hst (Finset.mem_singleton.mp h).symm⟩
          have hcut := MaxFlowMinCutWanted.flowValue_le_cutCapacity _ s t _ hfeas {s} hcutmem
          rw [ArcNetwork.cutCapacity_aggregate_eq_sum_leaving] at hcut
          have hsub : (Finset.univ.filter
              (fun e => tail e ∈ ({s} : Finset V) ∧ head e ∉ ({s} : Finset V))) ⊆ Finset.univ :=
            Finset.filter_subset _ _
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hcapnn e)
          have h2 : ∑ e : E, (cap e : ℝ) ≤ (Fintype.card E : ℝ) * (U : ℝ) := by
            have h := Finset.sum_le_card_nsmul Finset.univ (fun e => (cap e : ℝ)) (U : ℝ)
              (fun e _ => hcaple e)
            rwa [Finset.card_univ, nsmul_eq_mul] at h
          have hmU : (((Fintype.card E : ℤ) * U : ℤ) : ℝ)
              = (Fintype.card E : ℝ) * (U : ℝ) := by
            rw [Int.cast_mul, Int.cast_natCast]
          rw [hmU, hval]
          exact le_trans hcut (le_trans h1 h2)
      | some e =>
        simpa only [Pi.zero_apply, Int.cast_zero, withReturnCapacity,
          Option.elim_some] using hbds_some e
    exact ⟨hcons, hbds⟩

/-- Optimal augmented values are the negations of maximum dense flow values. -/
private theorem optimalValue_iff_isGreatest_flowValue {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (cap : E → ℤ) (U : ℤ) (s t : V)
    (F : ℝ) (hst : s ≠ t) (hcap : ∀ e, 1 ≤ cap e ∧ cap e ≤ U) :
    IsOptimalValue (withReturnTail tail t) (withReturnHead head s) 0 0 (withReturnCapacity cap U)
        returnCost F ↔
      IsGreatest {r | ∃ g : V → V → ℝ,
        MaxFlowMinCutWanted.IsFeasibleFlow
          (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))) s t g ∧
          MaxFlowMinCutWanted.flowValue s g = r} (-F) := by
  have hcapnn : ∀ e : E, (0 : ℝ) ≤ (cap e : ℝ) := by
    intro e
    have h1 : (0 : ℤ) ≤ cap e := le_trans zero_le_one (hcap e).1
    exact_mod_cast h1
  constructor
  · intro hleast
    obtain ⟨hmem, hlb⟩ := hleast
    obtain ⟨f₀, hf₀, hcost₀⟩ := hmem
    have hcost0' : cost returnCost f₀ = -f₀ none := cost_returnCost f₀
    have hneg : -F = f₀ none := by
      rw [← hcost₀, hcost0', neg_neg]
    have hedge0 := (feasibleFlow_augmented_iff tail head cap U s t f₀ hst hcap).mp hf₀
    obtain ⟨hedge0e, hnn0, hval0⟩ := hedge0
    have hfeas0 : MaxFlowMinCutWanted.IsFeasibleFlow
        (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))) s t
        (ArcNetwork.aggregate tail head (fun e => f₀ (some e))) :=
      (feasibleFlow_iff_exists_edgeST tail head cap U s t hcap _).mpr
        ⟨fun e => f₀ (some e), hedge0e, rfl⟩
    refine ⟨⟨ArcNetwork.aggregate tail head (fun e => f₀ (some e)), hfeas0,
      hval0.symm.trans hneg.symm⟩, ?_⟩
    intro r hr
    obtain ⟨g₁, hg₁, hval₁⟩ := hr
    obtain ⟨f₁, hf₁edge, hagg₁⟩ :=
      (feasibleFlow_iff_exists_edgeST tail head cap U s t hcap g₁).mp hg₁
    by_cases hnn : (0 : ℝ) ≤ MaxFlowMinCutWanted.flowValue s g₁
    · have hfeas1 : IsFeasibleFlow (withReturnTail tail t) (withReturnHead head s) 0 0
          (withReturnCapacity cap U)
          (fun e => e.elim (MaxFlowMinCutWanted.flowValue s g₁) f₁) := by
        apply (feasibleFlow_augmented_iff tail head cap U s t _ hst hcap).mpr
        refine ⟨hf₁edge, hnn, ?_⟩
        change MaxFlowMinCutWanted.flowValue s g₁ =
          MaxFlowMinCutWanted.flowValue s (ArcNetwork.aggregate tail head f₁)
        rw [hagg₁]
      have hcost1 := cost_returnCost
        (fun e => e.elim (MaxFlowMinCutWanted.flowValue s g₁) f₁)
      simp only [Option.elim_none] at hcost1
      have hle : F ≤ -(MaxFlowMinCutWanted.flowValue s g₁) :=
        (mem_lowerBounds.mp hlb) _ ⟨_, hfeas1, hcost1⟩
      rw [← hval₁]
      linarith
    · have hlt : MaxFlowMinCutWanted.flowValue s g₁ < 0 := not_le.mp hnn
      have hF0 : (0 : ℝ) ≤ -F := by
        rw [hneg]
        exact hnn0
      rw [← hval₁]
      linarith
  · intro hgreat
    obtain ⟨hmem, hub⟩ := hgreat
    obtain ⟨g₀, hg₀, hval₀⟩ := hmem
    have hzero : MaxFlowMinCutWanted.IsFeasibleFlow
        (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))) s t 0 := by
      refine ⟨fun u v => le_refl 0, fun u v => ?_, fun v _ _ => by simp⟩
      simp only [Pi.zero_apply, ArcNetwork.aggregate]
      exact Finset.sum_nonneg (fun e _ => hcapnn e)
    have hval00 : MaxFlowMinCutWanted.flowValue s (0 : V → V → ℝ) = 0 := by
      simp [MaxFlowMinCutWanted.flowValue]
    have hFnn : (0 : ℝ) ≤ -F := (mem_upperBounds.mp hub) 0 ⟨0, hzero, hval00⟩
    obtain ⟨f₀, hf₀edge, hagg₀⟩ :=
      (feasibleFlow_iff_exists_edgeST tail head cap U s t hcap g₀).mp hg₀
    have hnn0 : (0 : ℝ) ≤ MaxFlowMinCutWanted.flowValue s g₀ := by
      rw [hval₀]
      exact hFnn
    have hfeas0 : IsFeasibleFlow (withReturnTail tail t) (withReturnHead head s) 0 0
        (withReturnCapacity cap U)
        (fun e => e.elim (MaxFlowMinCutWanted.flowValue s g₀) f₀) := by
      apply (feasibleFlow_augmented_iff tail head cap U s t _ hst hcap).mpr
      refine ⟨hf₀edge, hnn0, ?_⟩
      change MaxFlowMinCutWanted.flowValue s g₀ =
        MaxFlowMinCutWanted.flowValue s (ArcNetwork.aggregate tail head f₀)
      rw [hagg₀]
    have hcost0 : cost returnCost
        (fun e => e.elim (MaxFlowMinCutWanted.flowValue s g₀) f₀) = F := by
      have h := cost_returnCost (fun e => e.elim (MaxFlowMinCutWanted.flowValue s g₀) f₀)
      simp only [Option.elim_none] at h
      have h2 : -(MaxFlowMinCutWanted.flowValue s g₀) = F := by
        rw [hval₀, neg_neg]
      exact h.trans h2
    refine ⟨⟨_, hfeas0, hcost0⟩, ?_⟩
    intro r hr
    obtain ⟨f₁, hf₁, hcost₁⟩ := hr
    have hedge1 := (feasibleFlow_augmented_iff tail head cap U s t f₁ hst hcap).mp hf₁
    obtain ⟨hedge1e, hnn1, hval1⟩ := hedge1
    have hfeas1 : MaxFlowMinCutWanted.IsFeasibleFlow
        (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))) s t
        (ArcNetwork.aggregate tail head (fun e => f₁ (some e))) :=
      (feasibleFlow_iff_exists_edgeST tail head cap U s t hcap _).mpr
        ⟨fun e => f₁ (some e), hedge1e, rfl⟩
    have hub1 : MaxFlowMinCutWanted.flowValue s
        (ArcNetwork.aggregate tail head (fun e => f₁ (some e))) ≤ -F :=
      (mem_upperBounds.mp hub) _ ⟨_, hfeas1, rfl⟩
    have hcost1' : cost returnCost f₁ = -f₁ none := cost_returnCost f₁
    rw [hcost₁] at hcost1'
    linarith

/-- Minimum-cost augmented flows are the feasible ones whose return flow dominates every dense
flow value. -/
private theorem minimumCostFlow_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (tail head : E → V) (cap : E → ℤ) (U : ℤ) (s t : V)
    (f : Option E → ℝ) (hst : s ≠ t) (hcap : ∀ e, 1 ≤ cap e ∧ cap e ≤ U) :
    IsMinimumCostFlow (withReturnTail tail t) (withReturnHead head s) 0 0
        (withReturnCapacity cap U) returnCost f ↔
      IsFeasibleFlow (withReturnTail tail t) (withReturnHead head s) 0 0
          (withReturnCapacity cap U) f ∧
        ∀ g : V → V → ℝ, MaxFlowMinCutWanted.IsFeasibleFlow
          (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))) s t g →
          MaxFlowMinCutWanted.flowValue s g ≤ f none := by
  constructor
  · intro hmin
    obtain ⟨hfeas, hopt⟩ := hmin
    have hcost : cost returnCost f = -f none := cost_returnCost f
    have hgreat :=
      (optimalValue_iff_isGreatest_flowValue tail head cap U s t _ hst hcap).mp hopt
    rw [hcost, neg_neg] at hgreat
    refine ⟨hfeas, fun g hg => ?_⟩
    have hmem : MaxFlowMinCutWanted.flowValue s g ∈ {r | ∃ g : V → V → ℝ,
        MaxFlowMinCutWanted.IsFeasibleFlow
          (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))) s t g ∧
          MaxFlowMinCutWanted.flowValue s g = r} := ⟨g, hg, rfl⟩
    exact (mem_upperBounds.mp hgreat.2) _ hmem
  · intro h
    obtain ⟨hfeas, hle⟩ := h
    have hcost : cost returnCost f = -f none := cost_returnCost f
    refine ⟨hfeas, ?_⟩
    apply (optimalValue_iff_isGreatest_flowValue tail head cap U s t _ hst hcap).mpr
    rw [hcost, neg_neg]
    refine ⟨?_, ?_⟩
    · have hedge := (feasibleFlow_augmented_iff tail head cap U s t f hst hcap).mp hfeas
      obtain ⟨hedgee, hnn, hval⟩ := hedge
      have hfeas : MaxFlowMinCutWanted.IsFeasibleFlow
          (ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))) s t
          (ArcNetwork.aggregate tail head (fun e => f (some e))) :=
        (feasibleFlow_iff_exists_edgeST tail head cap U s t hcap _).mpr
          ⟨fun e => f (some e), hedgee, rfl⟩
      exact ⟨_, hfeas, hval.symm⟩
    · intro r hr
      obtain ⟨g, hg, hval⟩ := hr
      rw [← hval]
      exact hle g hg

/-- **Integral minimum-cost flow setup and maximum-flow specialization.**
`IsIntegralInstance` specifies finite integer data with `|V| ≤ |E|`, total demand zero,
`lower ≤ upper`, bounds `U, C ≥ 1`, capacities and demands bounded by `U` and costs by `C`, while
`IsFeasibleFlow` allows real vectors. `IsOptimalValue` records an
attained least cost, and `IsMinimumCostFlow` records a feasible flow attaining it.
The bounds do not stipulate a polynomial exponent or guarantee feasibility.

For distinct source and sink, a network with `|V| ≤ |E|` and integer capacities
`1 ≤ cap e ≤ U` with `U ≥ 1`, adding a separately labelled arc `t → s` with upper
capacity `mU`, where `m = |E|` is the number of original arcs, and cost `-1`, and zero
demands, lower capacities, and original costs, reduces maximum flow to minimum cost. The
resulting data have bounds `mU` and `1`. Aggregation over parallel arcs agrees with the
vertex-pair feasible-flow prerequisite, and every feasible vertex-pair flow lifts to bounded
edge flows. A flow on the augmented network is feasible exactly when its restriction to the
original arcs is an edge `s`-`t` flow (`IsEdgeSTFlow`) and its return flow is nonnegative and
equals that flow's value (source net outflow); its objective is the negative of the return
flow. Optimal values and attaining flows correspond to maximum flow values.

Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian Probst Gutenberg, and
Sushant Sachdeva, *Maximum Flow and Minimum-Cost Flow in Almost-Linear Time*,
FOCS (2022), arXiv:2203.00671.
Jan van den Brand, Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian
Probst Gutenberg, Sushant Sachdeva, Aaron Sidford, *A Deterministic Almost-Linear
Time Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629. -/
public theorem maximumFlow_specialization
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (cap : E → ℤ) (U : ℤ) (s t : V)
    (hst : s ≠ t) (hm : Fintype.card V ≤ Fintype.card E)
    (hU : 1 ≤ U) (hcap : ∀ e, 1 ≤ cap e ∧ cap e ≤ U) :
    let tail' := withReturnTail tail t
    let head' := withReturnHead head s
    let upper' := withReturnCapacity cap U
    let capPair := ArcNetwork.aggregate tail head (fun e => (cap e : ℝ))
    IsIntegralInstance (0 : V → ℤ) (0 : Option E → ℤ) upper' returnCost
      ((Fintype.card E : ℤ) * U) 1 ∧
    (∀ g : V → V → ℝ,
      MaxFlowMinCutWanted.IsFeasibleFlow capPair s t g ↔
        ∃ f : E → ℝ, IsEdgeSTFlow tail head cap s t f ∧ ArcNetwork.aggregate tail head f = g) ∧
    (∀ f : Option E → ℝ,
      IsFeasibleFlow tail' head' 0 0 upper' f ↔
        IsEdgeSTFlow tail head cap s t (fun e => f (some e)) ∧
          0 ≤ f none ∧
          f none = MaxFlowMinCutWanted.flowValue s
            (ArcNetwork.aggregate tail head (fun e => f (some e)))) ∧
    (∀ f : Option E → ℝ, cost returnCost f = -f none) ∧
    (∀ F : ℝ,
      IsOptimalValue tail' head' 0 0 upper' returnCost F ↔
        IsGreatest {r | ∃ g : V → V → ℝ,
          MaxFlowMinCutWanted.IsFeasibleFlow capPair s t g ∧
            MaxFlowMinCutWanted.flowValue s g = r} (-F)) ∧
    (∀ f : Option E → ℝ,
      IsMinimumCostFlow tail' head' 0 0 upper' returnCost f ↔
        IsFeasibleFlow tail' head' 0 0 upper' f ∧
          ∀ g : V → V → ℝ, MaxFlowMinCutWanted.IsFeasibleFlow capPair s t g →
            MaxFlowMinCutWanted.flowValue s g ≤ f none) := by
  exact ⟨integralInstance_augmented cap U s t hst hm hU hcap,
    fun g => feasibleFlow_iff_exists_edgeST tail head cap U s t hcap g,
    fun f => feasibleFlow_augmented_iff tail head cap U s t f hst hcap,
    fun f => cost_returnCost f,
    fun F => optimalValue_iff_isGreatest_flowValue tail head cap U s t F hst hcap,
    fun f => minimumCostFlow_iff tail head cap U s t f hst hcap⟩

end MathlibExt.Combinatorics.Graph.IntegralMinCostFlow
