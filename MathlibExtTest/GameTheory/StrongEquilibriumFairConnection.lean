/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StrongEquilibriumFairConnection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for strong equilibria of fair connection games

* With one player, the bound says that every strong equilibrium builds a cheapest network, on a
  directed network by the theorem and on any network by `networkCost_le_harmonic_mul`.
* In the game without a strong equilibrium, each player has exactly its two routes, and they
  differ.
* There, the profile of the routes `e, c` and `b, f` is a pure Nash equilibrium in which both
  players pay `5`, while both pay `4` at the profile of the routes `a, b, c` and `b, c, d`; so it
  is not a strong equilibrium.
-/

open Finset MathlibExt.GameTheory MathlibExt.GameTheory.PotentialGame
open MathlibExt.GameTheory.FairConnection
open MathlibExt.GameTheory.FairConnection.StrongEquilibrium
open MathlibExt.GameTheory.FairConnection.StrongEquilibrium.NoStrongEquilibrium

namespace MathlibExtTest.GameTheory.StrongEquilibriumFairConnection

-- With one player on a directed network, `H_1 = 1`: a strong equilibrium builds a cheapest
-- network.
example {V E : Type*} [Fintype E] [DecidableEq E] (G : Game Unit V E)
    (hdir : ∀ x, G.bidirectional x = false) (s : G.Profile)
    (hs : IsStrongEquilibrium G.toFairCostSharing.toCongestionGame.cost s) (s' : G.Profile) :
    G.toFairCostSharing.networkCost s ≤ G.toFairCostSharing.networkCost s' := by
  have h := (networkCost_le_harmonic_mul_of_isStrongEquilibrium G).1 hdir s hs s'
  simpa [harmonic] using h

-- The bound needs no directed edges: with one player, `networkCost_le_harmonic_mul` gives it on
-- every network.
example {V E : Type*} [Fintype E] [DecidableEq E] (G : Game Unit V E) (s : G.Profile)
    (hs : IsStrongEquilibrium G.toFairCostSharing.toCongestionGame.cost s) (s' : G.Profile) :
    G.toFairCostSharing.networkCost s ≤ G.toFairCostSharing.networkCost s' := by
  have h := networkCost_le_harmonic_mul G.toFairCostSharing hs s'
  simpa [harmonic] using h

example : route₀ ≠ route₀' := by
  intro h
  have := congrArg Subtype.val h
  simp [route₀, route₀'] at this

example : route₁ ≠ route₁' := by
  intro h
  have := congrArg Subtype.val h
  simp [route₁, route₁'] at this

-- The profile of the routes `e, c` and `b, f`.
def first : game.Profile := fun i => match i with
  | 0 => route₀
  | 1 => route₁

-- The profile of the routes `a, b, c` and `b, c, d`.
def second : game.Profile := fun i => match i with
  | 0 => route₀'
  | 1 => route₁'

example : congestion.cost 0 first = 5 ∧ congestion.cost 1 first = 5 := by
  constructor <;>
  · rw [cost_eq]
    simp only [first, routeEdges_route₀, routeEdges_route₁]
    norm_num [game]

example : congestion.cost 0 second = 4 ∧ congestion.cost 1 second = 4 := by
  constructor <;>
  · rw [cost_eq]
    simp only [second, routeEdges_route₀', routeEdges_route₁']
    norm_num [game]

-- The profile `first` is a pure Nash equilibrium.
example : IsPureNash congestion.cost first := by
  intro i p
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rcases eq_route₀_or_eq_route₀' p with rfl | rfl
    · rw [cost_eq, cost_eq, Function.update_self, Function.update_of_ne (by decide)]
      simp only [first, routeEdges_route₀, routeEdges_route₁]
      norm_num [game]
    · rw [cost_eq, cost_eq, Function.update_self, Function.update_of_ne (by decide)]
      simp only [first, routeEdges_route₀, routeEdges_route₀', routeEdges_route₁]
      norm_num [game]
  · rcases eq_route₁_or_eq_route₁' p with rfl | rfl
    · rw [cost_eq, cost_eq, Function.update_self, Function.update_of_ne (by decide)]
      simp only [first, routeEdges_route₀, routeEdges_route₁]
      norm_num [game]
    · rw [cost_eq, cost_eq, Function.update_self, Function.update_of_ne (by decide)]
      simp only [first, routeEdges_route₀, routeEdges_route₁, routeEdges_route₁']
      norm_num [game]

example : ¬IsStrongEquilibrium congestion.cost first :=
  fun h => not_exists_isStrongEquilibrium ⟨first, h⟩

private def sharedEdge : FairCostSharing Bool Unit (fun _ => Unit) where
  uses _ _ := {()}
  edgeCost _ := 2
  edgeCost_nonneg _ := by norm_num

example :
    coalitionPotential sharedEdge ({false} : Finset Bool) (fun _ => ()) = 2 ∧
    coalitionPotential sharedEdge ({false, true} : Finset Bool) (fun _ => ()) = 3 := by
  norm_num [coalitionPotential, sharedEdge, harmonic, Finset.sum_range_succ]

end MathlibExtTest.GameTheory.StrongEquilibriumFairConnection
