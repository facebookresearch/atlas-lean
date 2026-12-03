/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalConnectionGame
import Mathlib.Tactic.NormNum

/-!
# Two-vertex connection games

One purchase makes an undirected link. Buying it from both ends leaves the graph unchanged
but increases the sum of payments. Without a link, the distance between the two vertices
is infinite even at a zero edge price.
-/

open MathlibExt.GameTheory.LocalConnection Finset
open scoped NNReal ENNReal

namespace LocalConnectionGameTests

private def other (u : Bool) : {v : Bool // v ≠ u} :=
  ⟨!u, by cases u <;> decide⟩

private def oneBuyer : Profile Bool
  | false => {other false}
  | true => ∅

private def bothBuy : Profile Bool := fun u => {other u}
private def noPurchases : Profile Bool := fun _ => ∅

private theorem boolUniv : (univ : Finset Bool) = {false, true} := by
  ext u
  cases u <;> simp

example : (network oneBuyer).Adj true false ∧ ¬buys oneBuyer true false := by
  simp [network_adj_iff, buys, oneBuyer, other]

private theorem oneBuyer_network : network oneBuyer = ⊤ := by
  ext u v
  cases u <;> cases v <;> simp [network_adj_iff, buys, oneBuyer, other]

private theorem bothBuy_network : network bothBuy = ⊤ := by
  ext u v
  cases u <;> cases v <;> simp [network_adj_iff, buys, bothBuy, other]

private theorem noPurchases_network : network noPurchases = ⊥ := by
  ext u v
  simp [network_adj_iff, buys, noPurchases]

private theorem complete_distance : totalDistance (⊤ : SimpleGraph Bool) = 2 := by
  norm_num [totalDistance, distanceCost, SimpleGraph.edist_top, boolUniv]

example : socialCost 2 oneBuyer = 4 := by
  rw [socialCost_eq, oneBuyer_network, complete_distance]
  norm_num [purchaseCount, oneBuyer, boolUniv]

example : socialCost 2 bothBuy = 6 := by
  rw [socialCost_eq, bothBuy_network, complete_distance]
  norm_num [purchaseCount, bothBuy, boolUniv]

example : networkCost 2 (network bothBuy) = 4 := by
  classical
  have he : Nat.card (⊤ : SimpleGraph Bool).edgeSet = 1 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [bothBuy_network, networkCost, complete_distance, he]
  norm_num

example : playerCost 0 noPurchases false = ∞ := by
  rw [playerCost, noPurchases_network]
  simp [distanceCost, SimpleGraph.edist_bot]

end LocalConnectionGameTests
