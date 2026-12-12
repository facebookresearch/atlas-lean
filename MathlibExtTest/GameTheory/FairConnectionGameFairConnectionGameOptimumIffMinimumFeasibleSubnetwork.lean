/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairConnectionGameFairConnectionGameOptimumIffMinimumFeasibleSubnetwork
import Mathlib.Tactic.NormNum

/-! # Tests for the social optimum of a fair connection game

On the two-player two-parallel-edge network, the shared-edge profile is socially optimal
with network cost `4`, the split profile is not optimal, and a minimum-cost feasible
subnetwork exists. Both directions of
`MetaMathlibExt.fairConnectionGame_optimum_iff_minimum_feasible_subnetwork` are exercised,
as well as the attainment of the optimum.
-/

namespace MathlibExtTest.GameTheory.FairConnectionGameFairConnectionGameOptimumIffMinimumFeasibleSubnetwork

open MathlibExt.GameTheory.FairConnection

/-- Two parallel edges from `false` to `true`: only `false` is bidirectional. Players travel
in opposite directions. -/
private def game : Game Bool Bool Bool where
  tail _ := false
  head _ := true
  bidirectional e := !e
  edgeCost e := if e then 3 else 4
  edgeCost_nonneg e := by cases e <;> norm_num
  source i := i
  sink i := !i

private def forward (e : Bool) : game.Strategy false :=
  ⟨[(e, true)], by
    constructor
    · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    · simp [game]⟩

private def backward : game.Strategy true :=
  ⟨[(false, false)], by
    constructor
    · exact ⟨Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩
    · simp [game]⟩

private def profile (forwardEdge : Bool) : game.Profile
  | false => forward forwardEdge
  | true => backward

/-- Every route of the backward player uses the shared bidirectional edge: from `true` the
only first step is the reverse traversal of edge `false`. -/
private theorem mem_of_strategy_true (p : game.Strategy true) :
    false ∈ game.routeEdges p := by
  have hw := p.property.1
  cases hv : p.val with
  | nil =>
    rw [hv] at hw
    simp [Game.IsWalk, game] at hw
  | cons hd tl =>
    obtain ⟨e, w⟩ := hd
    rw [hv] at hw
    have hall : e = false := by
      have h1 := hw.1
      simp [Game.Allows, game] at h1
      exact h1.1
    simp [Game.routeEdges, hv, hall]

/-- The singleton `{false}` connects both terminal pairs. -/
private theorem feasible_singleton : game.IsFeasible {false} := by
  intro i
  cases i
  · exact ⟨forward false, by decide⟩
  · exact ⟨backward, by decide⟩

/-- The singleton `{false}` is a minimum-cost feasible subnetwork: every feasible subnetwork
contains edge `false` (used by the backward player's route) and hence costs at least `4`. -/
private theorem mincost (F : Finset Bool) (hF : game.IsFeasible F) :
    game.subnetworkCost {false} ≤ game.subnetworkCost F := by
  obtain ⟨p, hp⟩ := hF true
  have hmem : false ∈ F := hp (mem_of_strategy_true p)
  have hsub : ({false} : Finset Bool) ⊆ F := Finset.singleton_subset_iff.mpr hmem
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun e _ _ => game.edgeCost_nonneg e)
  simpa [Game.subnetworkCost] using hle

/-- Every terminal pair admits a route. -/
private theorem hconnect : ∀ i, Nonempty (game.Strategy i)
  | false => ⟨forward false⟩
  | true => ⟨backward⟩

-- The shared-edge profile builds only edge `false`, at network cost `4`.
example : game.toFairCostSharing.networkCost (profile false) = 4 := by
  have hused : game.usedEdges (profile false) = {false} := by decide
  rw [game.networkCost_eq_subnetworkCost, Game.subnetworkCost, hused, Finset.sum_singleton]
  norm_num [game]

-- The shared-edge profile is socially optimal: its used-edge union is feasible and of
-- minimum cost, so the backward direction of the characterization applies.
example : ∀ t : game.Profile,
    game.toFairCostSharing.networkCost (profile false) ≤
      game.toFairCostSharing.networkCost t := by
  have hused : game.usedEdges (profile false) = {false} := by decide
  have hiff := (MetaMathlibExt.fairConnectionGame_optimum_iff_minimum_feasible_subnetwork
    Bool Bool Bool game hconnect).2 (profile false)
  apply hiff.mpr
  rw [hused]
  exact ⟨feasible_singleton, mincost⟩

-- The split profile is not socially optimal: its used-edge union `{false, true}` costs `7`
-- while the feasible `{false}` costs `4`, so the forward direction refutes optimality.
example : ¬ ∀ t : game.Profile,
    game.toFairCostSharing.networkCost (profile true) ≤
      game.toFairCostSharing.networkCost t := by
  have hused : game.usedEdges (profile true) = {false, true} := by decide
  have hiff := (MetaMathlibExt.fairConnectionGame_optimum_iff_minimum_feasible_subnetwork
    Bool Bool Bool game hconnect).2 (profile true)
  rw [hused] at hiff
  intro hopt
  have hmin := (hiff.mp hopt).2 {false} feasible_singleton
  have h7 : game.subnetworkCost {false, true} = 7 := by
    rw [Game.subnetworkCost, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [game]
  have h4 : game.subnetworkCost {false} = 4 := by
    rw [Game.subnetworkCost, Finset.sum_singleton]
    norm_num [game]
  rw [h7, h4] at hmin
  norm_num at hmin

-- Corollary: the attained social optimum yields a minimum-cost feasible subnetwork.
example : ∃ F, game.IsFeasible F ∧
    ∀ F' : Finset Bool, game.IsFeasible F' →
      game.subnetworkCost F ≤ game.subnetworkCost F' := by
  obtain ⟨s, hs⟩ := (MetaMathlibExt.fairConnectionGame_optimum_iff_minimum_feasible_subnetwork
    Bool Bool Bool game hconnect).1
  exact ⟨game.usedEdges s, ((MetaMathlibExt.fairConnectionGame_optimum_iff_minimum_feasible_subnetwork
    Bool Bool Bool game hconnect).2 s).mp hs⟩

end MathlibExtTest.GameTheory.FairConnectionGameFairConnectionGameOptimumIffMinimumFeasibleSubnetwork
