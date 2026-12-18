/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Edmonds' disjoint arborescences theorem

A finite directed multigraph with root `r` contains `k` pairwise arc-disjoint spanning
out-arborescences rooted at `r` if and only if every nonempty vertex subset excluding `r` has at
least `k` entering arcs.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Pairwise
public import Mathlib.Logic.Relation
public import Mathlib.Order.Disjoint
public import MathlibExt.Combinatorics.Graph.HoffmanCirculation

@[expose] public section

namespace WantedExt.GraphTheory.EdmondsDisjointArborescences

/-- A spanning `r`-arborescence of a directed multigraph with vertex type `V` and arc type `A`:
an arc set `B` with no arc into `r`, exactly one arc into every other vertex, and every vertex
reachable from `r` along arcs of `B`. -/
def IsSpanningArborescence {V A : Type*} [DecidableEq A]
    (tail head : A → V) (B : Finset A) (r : V) : Prop :=
  (∀ a ∈ B, head a ≠ r) ∧
    (∀ v, v ≠ r → ∃! a, a ∈ B ∧ head a = v) ∧
    ∀ v, Relation.ReflTransGen (fun u w : V => ∃ a ∈ B, tail a = u ∧ head a = w) r v

/-- Edmonds' disjoint arborescences theorem: a finite directed multigraph `D = (V, A)` with root
`r` contains `k` pairwise arc-disjoint spanning out-arborescences rooted at `r` if and only if
every nonempty vertex set `U` excluding `r` has at least `k` entering arcs. The multigraph is
modelled by an arc type `A` with `tail` and `head` maps, so parallel arcs are distinct arcs:
they count separately in arc-disjointness and in entering-arc counts. Each arborescence is an
arc set `B i` with in-degree `0` at `r`, in-degree `1` elsewhere, and every vertex reachable
from `r`. Entering-arc counts use `MathlibExt.Combinatorics.Graph.ArcNetwork.enteringArcs`.
Finiteness of `V` and `A` is by the `Fintype` instances, and `k : ℕ` gives `k ≥ 0`.
Equivalently, in the extended natural numbers, the supremum of the feasible integers `k ≥ 0`
equals the infimum of `|δⁱⁿ(U)|` over nonempty `U ⊆ V ∖ {r\}`. Both sides are `⊤` when
`V = {r\}`.

Source: J. Edmonds, "Edge-disjoint branchings", in *Combinatorial Algorithms* (R. Rustin, ed.),
1973, Theorem 1; see also L. Lovász, "On two minimax theorems in graph", 1976, Theorem 2, and
A. Schrijver, *Combinatorial Optimization*, Vol. B, §53.1, Theorem 53.1. -/
public theorem_wanted edmondsDisjointArborescences {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (tail head : A → V) (r : V) :
    (∀ k : ℕ, (∃ B : Fin k → Finset A,
      (∀ i, IsSpanningArborescence tail head (B i) r) ∧
        Pairwise (Function.onFun Disjoint B)) ↔
      ∀ U : Finset V, U.Nonempty → r ∉ U →
        k ≤ (MathlibExt.Combinatorics.Graph.ArcNetwork.enteringArcs tail head U).card) ∧
    (⨆ k : ℕ, ⨆ _ : ∃ B : Fin k → Finset A,
      (∀ i, IsSpanningArborescence tail head (B i) r) ∧
        Pairwise (Function.onFun Disjoint B), (k : ℕ∞)) =
      ⨅ U : Finset V, ⨅ _ : U.Nonempty, ⨅ _ : r ∉ U,
        ((MathlibExt.Combinatorics.Graph.ArcNetwork.enteringArcs tail head U).card : ℕ∞)

end WantedExt.GraphTheory.EdmondsDisjointArborescences
