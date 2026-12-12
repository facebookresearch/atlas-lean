/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Bounds.Defs

@[expose] public section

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

/-- Real vectors with zero net inflow at every vertex. -/
def IsCirculation {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (Δ : E → ℝ) : Prop :=
  (EndpointMapMultigraph.orientedIncidence head tail).mulVec Δ = 0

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

/-- **Integral minimum-cost flow setup and maximum-flow specialization.**
`IsIntegralInstance` specifies finite integer data with `|V| ≤ |E|`, total demand zero,
`lower ≤ upper`, bounds `U, C ≥ 1`, capacities and demands bounded by `U` and costs by `C`, while
`IsFeasibleFlow` and `IsCirculation` allow real vectors. `IsOptimalValue` records an
attained least cost, and `IsMinimumCostFlow` records a feasible flow attaining it.
The bounds do not stipulate a polynomial exponent or guarantee feasibility.

For distinct source and sink, a network with `|V| ≤ |E|` and integer capacities
`1 ≤ cap e ≤ U` with `U ≥ 1`, adding a separately labelled arc `t → s` with upper
capacity `mU` and cost `-1`, and zero demands, lower capacities, and original costs,
reduces maximum flow to minimum cost. The resulting data have bounds `mU` and `1`.
Aggregation over parallel arcs agrees with the vertex-pair feasible-flow prerequisite,
and every feasible vertex-pair flow lifts to bounded edge flows. Feasible augmented
flows have nonnegative return flow equal to source net outflow; their objective is
its negative. Optimal values and attaining flows correspond to maximum flow values.

Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian Probst Gutenberg, and
Sushant Sachdeva, *Maximum Flow and Minimum-Cost Flow in Almost-Linear Time*,
FOCS (2022), arXiv:2203.00671.
Jan van den Brand, Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian
Probst Gutenberg, Sushant Sachdeva, Aaron Sidford, *A Deterministic Almost-Linear
Time Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629. -/
theorem_wanted maximumFlow_specialization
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
            MaxFlowMinCutWanted.flowValue s g ≤ f none)

end MathlibExt.Combinatorics.Graph.IntegralMinCostFlow
