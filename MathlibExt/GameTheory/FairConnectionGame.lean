/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame
public import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn

/-! # Fair connection games

Players choose simple routes between specified terminals in a network with nonnegative edge
costs. Edge labels distinguish parallel edges; the two directions of a bidirectional edge use
one label and share its cost. The game is a specialization of fair cost sharing. Its used-edge
union is a feasible subnetwork. Conversely a feasible subnetwork contains a route for each
player, whose union costs no more than the subnetwork.

## References

* E. Anshelevich, A. Dasgupta, J. Kleinberg, É. Tardos, T. Wexler and T. Roughgarden,
  "The Price of Stability for Network Design with Fair Cost Allocation",
  SIAM J. Comput. 38(4) (2008), 1602–1623, §1 (pair-terminal model and network cost)
  and §2 (equal edge shares).
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairConnection

open Finset
open PotentialGame

/-- A network with nonnegative edge costs and a source and sink for each player. Each label
names one edge; a bidirectional edge can be traversed in either direction. Distinct labels
can have the same endpoints. -/
structure Game (I V E : Type*) where
  /-- The tail of an edge. -/
  tail : E → V
  /-- The head of an edge. -/
  head : E → V
  /-- Whether the reverse traversal of an edge is allowed. -/
  bidirectional : E → Bool
  /-- The up-front cost of an edge, the same for either allowable direction. -/
  edgeCost : E → ℝ
  /-- All edge costs are nonnegative. -/
  edgeCost_nonneg : ∀ e, 0 ≤ edgeCost e
  /-- The player's source. -/
  source : I → V
  /-- The player's sink. -/
  sink : I → V

namespace Game

variable {I V E : Type*} (G : Game I V E)

/-- An edge can be traversed from its tail to its head, or in reverse if bidirectional. -/
def Allows (e : E) (u v : V) : Prop :=
  (u = G.tail e ∧ v = G.head e) ∨ (G.bidirectional e = true ∧ u = G.head e ∧ v = G.tail e)

/-- A walk from `u` to `v`, written as a list of pairs of an edge label and the vertex just
reached. The empty walk stays at its starting vertex. -/
def IsWalk : V → List (E × V) → V → Prop
  | u, [], v => u = v
  | u, (e, w) :: steps, v => G.Allows e u w ∧ IsWalk w steps v

/-- A strategy of player `i` is a walk from that player's source to their sink whose visited
vertices, including the source, are all distinct. -/
def Strategy (i : I) :=
  {steps : List (E × V) // G.IsWalk (G.source i) steps (G.sink i) ∧
    (G.source i :: steps.map Prod.snd).Nodup}

/-- A profile chooses one simple source-to-sink route for each player. -/
abbrev Profile := ∀ i, G.Strategy i

/-- There are only finitely many simple routes for any player on a finite network. -/
instance [Finite V] [Finite E] (i : I) : Finite (G.Strategy i) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  have bound (p : G.Strategy i) : p.val.length < Fintype.card V := by
    have hc : (G.source i :: p.val.map Prod.snd).toFinset.card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup p.property.2, List.length_cons, List.length_map] at hc
    exact hc
  let enc (p : G.Strategy i) : Σ n : Fin (Fintype.card V), Fin n.val → E × V :=
    ⟨⟨p.val.length, bound p⟩, p.val.get⟩
  refine Finite.of_injective enc ?_
  intro p q h
  apply Subtype.ext
  have h' := congrArg (fun x : Σ n : Fin (Fintype.card V), Fin n.val → E × V =>
    List.ofFn x.2) h
  simpa [enc] using h'

variable [DecidableEq E]

/-- The distinct labels of the edges traversed by the player's route. -/
def routeEdges {i : I} (p : G.Strategy i) : Finset E := (p.val.map Prod.fst).toFinset

/-- The fair cost-sharing game that splits the cost of an edge equally among all players
whose routes use that edge. -/
def toFairCostSharing : FairCostSharing I E G.Strategy where
  uses _ p := G.routeEdges p
  edgeCost := G.edgeCost
  edgeCost_nonneg := G.edgeCost_nonneg

/-- The cost of constructing a subnetwork is the sum of its distinct edge costs. -/
noncomputable def subnetworkCost (F : Finset E) : ℝ := ∑ e ∈ F, G.edgeCost e

/-- A subnetwork is feasible if it contains a simple source-to-sink route for each player. -/
def IsFeasible (F : Finset E) : Prop :=
  ∀ i, ∃ p : G.Strategy i, G.routeEdges p ⊆ F

variable [Fintype I]

/-- The union of the edge labels used by the players' chosen routes. -/
def usedEdges (s : G.Profile) : Finset E := univ.biUnion fun i => G.routeEdges (s i)

/-- The edge union of any profile is a feasible subnetwork. -/
theorem isFeasible_usedEdges (s : G.Profile) : G.IsFeasible (G.usedEdges s) := by
  intro i
  exact ⟨s i, fun e he => mem_biUnion.mpr ⟨i, mem_univ _, he⟩⟩

/-- Every feasible subnetwork contains the edge union of some profile. -/
theorem IsFeasible.exists_usedEdges_subset {F : Finset E} (h : G.IsFeasible F) :
    ∃ s : G.Profile, G.usedEdges s ⊆ F := by
  classical
  choose s hs using h
  exact ⟨s, fun _ he => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact hs i hi⟩

/-- The social network cost of a profile counts exactly the distinct edges used by its routes. -/
theorem networkCost_eq_subnetworkCost [Fintype E] (s : G.Profile) :
    G.toFairCostSharing.networkCost s = G.subnetworkCost (G.usedEdges s) := by
  classical
  unfold FairCostSharing.networkCost subnetworkCost
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, usedEdges, mem_biUnion]
  change 0 < (univ.filter fun i => e ∈ G.routeEdges (s i)).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- The costs attainable within a bound by feasible subnetworks are exactly the bounds
attainable by players' route profiles. The forward direction uses nonnegative edge costs:
choosing routes inside a feasible subnetwork may only reduce the cost of its edge union. -/
theorem exists_feasible_cost_le_iff [Fintype E] (c : ℝ) :
    (∃ F, G.IsFeasible F ∧ G.subnetworkCost F ≤ c) ↔
      ∃ s : G.Profile, G.toFairCostSharing.networkCost s ≤ c := by
  constructor
  · rintro ⟨F, hF, hc⟩
    obtain ⟨s, hs⟩ := hF.exists_usedEdges_subset G
    refine ⟨s, ?_⟩
    rw [G.networkCost_eq_subnetworkCost]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs fun e _ _ => G.edgeCost_nonneg e).trans hc
  · rintro ⟨s, hs⟩
    exact ⟨G.usedEdges s, G.isFeasible_usedEdges s, G.networkCost_eq_subnetworkCost s ▸ hs⟩

end Game
end MathlibExt.GameTheory.FairConnection
