/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Basic
public import Mathlib.Topology.UniformSpace.Real
public import MathlibExt.GameTheory.SelfishRouting

/-! # Pigou bound of a class of latency functions -/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting

open Finset
open scoped NNReal ENNReal

/-- Two-link Pigou network for latency `c` and demand `r`: each path is its own edge,
edge `0` has constant latency `c r` and edge `1` has latency `c`. This generalizes
`pigou`, the case of identity latency and unit demand. -/
def pigouNetwork (c : ℝ → ℝ) (r : ℝ) : RoutingInstance (Fin 2) Unit (Fin 2) where
  commodity _ := ()
  edges p := {p}
  latency e x := if e = 0 then c r else c x

/-- All demand on the variable-latency path of a two-link Pigou network. -/
def pigouEquilibriumFlow (r : ℝ) : Fin 2 → ℝ := ![0, r]

/-- An arbitrary split: `x` units on the variable-latency path and `r - x` on the
constant-latency path. -/
def pigouSplitFlow (r x : ℝ) : Fin 2 → ℝ := ![r - x, x]

/-- The equilibrium cost `r * c r` of a two-link Pigou network. -/
def pigouEquilibriumCost (c : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * c r

/-- The split cost `x * c x + (r - x) * c r` of a two-link Pigou network. -/
def pigouSplitCost (c : ℝ → ℝ) (r x : ℝ) : ℝ :=
  x * c x + (r - x) * c r

/-- In a two-link Pigou network each edge is its own path, so edge flows equal path flows. -/
theorem pigouNetwork_edgeFlow (c : ℝ → ℝ) (r : ℝ) (f : Fin 2 → ℝ) (e : Fin 2) :
    (pigouNetwork c r).edgeFlow f e = f e := by
  simp [RoutingInstance.edgeFlow, pigouNetwork, Finset.sum_filter]

/-- The network cost of the all-on-one-link flow is the equilibrium cost. -/
theorem pigouNetwork_cost_equilibriumFlow (c : ℝ → ℝ) (r : ℝ) :
    (pigouNetwork c r).cost (pigouEquilibriumFlow r) = pigouEquilibriumCost c r := by
  simp only [RoutingInstance.cost, pigouNetwork_edgeFlow]
  simp [pigouNetwork, pigouEquilibriumFlow, pigouEquilibriumCost, Fin.sum_univ_two]
  ring

/-- The network cost of an arbitrary split is the split cost. -/
theorem pigouNetwork_cost_splitFlow (c : ℝ → ℝ) (r x : ℝ) :
    (pigouNetwork c r).cost (pigouSplitFlow r x) = pigouSplitCost c r x := by
  simp only [RoutingInstance.cost, pigouNetwork_edgeFlow]
  simp [pigouNetwork, pigouSplitFlow, pigouSplitCost, Fin.sum_univ_two]
  ring

/-- The Pigou ratio of equilibrium to split cost, counting a zero-cost comparison as `1`. -/
noncomputable def pigouRatio (c : ℝ → ℝ) (r x : ℝ) : ℝ≥0∞ :=
  if pigouSplitCost c r x = 0 then 1
  else ENNReal.ofReal (pigouEquilibriumCost c r / pigouSplitCost c r x)

/-- **Pigou bound of a class of latency functions.** For a nonempty class `C` of
nonnegative continuous nondecreasing latency functions, the Pigou bound is the supremum
of `pigouRatio` over `c ∈ C` and nonnegative demands `r` and splits `x`, and lies in
`[1, ∞]`. The ratio compares the equilibrium cost `r * c r` of routing all demand on the
variable-latency link of the two-link Pigou network `pigouNetwork c r` against the cost
`x * c x + (r - x) * c r` of an arbitrary split; a zero-cost comparison counts as `1`.
Nonemptiness is the implicit scope of the source's lower bound `1`, witnessed by the
comparison at `r = x = 0`.

Sources: T. Roughgarden, "The Price of Anarchy is Independent of the Network Topology",
*Journal of Computer and System Sciences*, 2003; T. Roughgarden, *CS364A: Algorithmic Game
Theory, Lecture Notes*, Stanford University, Fall 2013. -/
public def_wanted pigouBound (C : Set (ℝ → ℝ)) (hC : C.Nonempty)
    (hnn : ∀ c ∈ C, ∀ x : ℝ, 0 ≤ x → 0 ≤ c x)
    (hcont : ∀ c ∈ C, ContinuousOn c (Set.Ici 0))
    (hmono : ∀ c ∈ C, MonotoneOn c (Set.Ici 0)) :
    {α : ℝ≥0∞ // 1 ≤ α ∧
      α = ⨆ (c : C) (r : ℝ≥0) (x : ℝ≥0), pigouRatio c.val (r : ℝ) (x : ℝ)}

end MathlibExt.GameTheory.SelfishRouting
