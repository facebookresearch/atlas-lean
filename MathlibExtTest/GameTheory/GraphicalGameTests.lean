/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GraphicalGame
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory

private def edge : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun i j ↦ i = 0 ∧ j = 1)

private theorem near : (1 : Fin 3) ∈ graphClosedNeighborhood edge 0 := by
  simp [edge]

private theorem far : (2 : Fin 3) ∉ graphClosedNeighborhood edge 0 := by
  simp [edge]

private abbrev Actions (i : Fin 3) := Fin (i.val + 2)

private def zeroProfile (i : Fin 3) : Actions i := ⟨0, Nat.zero_lt_succ _⟩

private noncomputable def localGame : GraphicalGame (Fin 3) Actions where
  graph := edge
  localPayoff i s :=
    (s ⟨i, by simp⟩).val + if h : i = 0 then (s ⟨1, h.symm ▸ near⟩).val else 0
  strategy_nonempty i := ⟨zeroProfile i⟩

private theorem payoff_zero (s : ∀ i, Actions i) :
    localGame.toStrategicGame.payoff 0 s = ((s 0).val : ℝ) + (s 1).val := rfl

private theorem payoff_two (s : ∀ i, Actions i) :
    localGame.toStrategicGame.payoff 2 s = (s 2).val := by
  unfold GraphicalGame.toStrategicGame localGame
  have h : (2 : Fin 3) ≠ 0 := by decide
  simp [h]

-- Player zero sees both its own action and its neighbour's action, not the isolated vertex.
example : localGame.toStrategicGame.payoff 0 zeroProfile = 0 := by
  norm_num [payoff_zero, zeroProfile]

example :
    localGame.toStrategicGame.payoff 0 (Function.update zeroProfile 0 ⟨1, by decide⟩) = 1 := by
  rw [payoff_zero, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  norm_num [zeroProfile]

example :
    localGame.toStrategicGame.payoff 0 (Function.update zeroProfile 1 ⟨2, by decide⟩) = 2 := by
  rw [payoff_zero, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  norm_num [zeroProfile]

example :
    localGame.toStrategicGame.payoff 0 (Function.update zeroProfile 2 ⟨3, by decide⟩) = 0 := by
  rw [localGame.payoff_update_of_notMem_closedNeighborhood far]
  norm_num [payoff_zero, zeroProfile]

-- The isolated player still sees its own action.
example :
    localGame.toStrategicGame.payoff 2 (Function.update zeroProfile 2 ⟨3, by decide⟩) = 3 := by
  rw [payoff_two, Function.update_self]
  norm_num

private def distantGame : StrategicGame (Fin 3) Actions where
  payoff _ s := (s 2).val
  strategy_nonempty i := ⟨zeroProfile i⟩

example : (GraphicalGame.ofStrategicGame distantGame).graph = ⊤ := rfl

-- The complete-graph representation must retain a payoff that uses another player's action.
example : (GraphicalGame.ofStrategicGame distantGame).toStrategicGame.payoff 0
    (Function.update zeroProfile 2 ⟨3, by decide⟩) = 3 := by
  norm_num [GraphicalGame.toStrategicGame_ofStrategicGame, distantGame, Function.update]
