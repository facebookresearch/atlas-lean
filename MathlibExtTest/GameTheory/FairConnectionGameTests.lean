/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairConnectionGame
import Mathlib.Tactic.NormNum

/-! Regression examples for fair connection games with two players and two parallel edges. -/

namespace MathlibExtTest.GameTheory.FairConnectionGame

open MathlibExt.GameTheory.FairConnection
open MathlibExt.GameTheory.PotentialGame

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

-- The parallel directed edge cannot be used backwards to connect the second player's terminals.
example : ¬ game.IsWalk true [(true, false)] false := by
  simp [Game.IsWalk, Game.Allows, game]

-- These two traversals form a walk, but cycling back to the source makes it nonsimple.
example : game.IsWalk false [(false, true), (false, false)] false ∧
    ¬ ((false : Bool) ::
      ([(false, true), (false, false)] : List (Bool × Bool)).map Prod.snd).Nodup := by
  simp [Game.IsWalk, Game.Allows, game]

-- Opposite traversals share a resource when they use the same undirected edge label.
example : game.toFairCostSharing.toCongestionGame.cost false (profile false) = 2 := by
  have he : game.routeEdges (profile false false) = {false} := by decide
  have hn : game.toFairCostSharing.toCongestionGame.load (profile false) false = 2 := by decide
  change (∑ e ∈ game.routeEdges (profile false false),
    game.edgeCost e / game.toFairCostSharing.toCongestionGame.load (profile false) e) = 2
  rw [he, Finset.sum_singleton, hn]
  norm_num [game]

private theorem usedEdges_shared : game.usedEdges (profile false) = {false} := by decide

example : game.toFairCostSharing.networkCost (profile false) = 4 := by
  rw [game.networkCost_eq_subnetworkCost, Game.subnetworkCost, usedEdges_shared,
    Finset.sum_singleton]
  norm_num [game]

-- Using two labels with the same endpoints builds two edges, even though their endpoints agree.
example : game.toFairCostSharing.networkCost (profile true) = 7 := by
  have he : game.usedEdges (profile true) = {false, true} := by decide
  rw [game.networkCost_eq_subnetworkCost, Game.subnetworkCost, he]
  norm_num [game, Finset.sum_insert, Finset.sum_singleton]

example : ∃ F, game.IsFeasible F ∧ game.subnetworkCost F ≤ 4 :=
  (game.exists_feasible_cost_le_iff 4).mpr ⟨profile false, by
    rw [game.networkCost_eq_subnetworkCost, Game.subnetworkCost, usedEdges_shared,
      Finset.sum_singleton]
    norm_num [game]⟩

end MathlibExtTest.GameTheory.FairConnectionGame
