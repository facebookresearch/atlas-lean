/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GraphicalGame.Basic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation

namespace MathlibExt.GameTheory.GraphicalGame.Test

open SimpleGraph

-- Every player of the path `0 — 1 — 2` is in the closed neighbourhood of the middle player.
private theorem mem_closedNbhd_one (j : Fin 3) :
    j ∈ insert (1 : Fin 3) ((pathGraph 3).neighborSet 1) := by
  fin_cases j <;> simp [pathGraph_adj]

-- On the path `0 — 1 — 2`, the end player `0` does not see the other end player `2`.
private theorem ne_two_of_mem_closedNbhd_zero {j : Fin 3}
    (hj : j ∈ insert (0 : Fin 3) ((pathGraph 3).neighborSet 0)) : j ≠ 2 := by
  fin_cases j <;> simp_all [pathGraph_adj]

-- On the path `0 — 1 — 2` with two strategies each, the middle player scores `1` when the two end
-- players match, and each end player scores `1` when it matches the middle player.
private def pathGame : GraphicalGame (Fin 3) (fun _ => Bool) where
  graph := pathGraph 3
  localPayoff i t :=
    if h : i = 1 then
      if t ⟨0, h ▸ mem_closedNbhd_one 0⟩ = t ⟨2, h ▸ mem_closedNbhd_one 2⟩ then 1 else 0
    else
      if t ⟨i, Set.mem_insert i _⟩ = t ⟨1, Set.mem_insert_of_mem i (by
        fin_cases i <;> simp_all [pathGraph_adj])⟩ then 1 else 0

-- The middle player's payoff is computed from both end players.
example : pathGame.payoff 1 ![true, false, true] = 1 := by
  simp [payoff, pathGame]

example : pathGame.payoff 1 ![true, false, false] = 0 := by
  simp [payoff, pathGame]

-- An end player's payoff is computed from itself and the middle player.
example : pathGame.payoff 0 ![false, false, true] = 1 := by
  simp [payoff, pathGame]

-- Changing the strategy of player `2` leaves the payoff of player `0` unchanged.
example (s : Fin 3 → Bool) (b : Bool) :
    pathGame.payoff 0 (Function.update s 2 b) = pathGame.payoff 0 s :=
  payoff_congr pathGame 0 fun _ hj =>
    Function.update_of_ne (ne_two_of_mem_closedNbhd_zero hj) b s

-- With infinitely many players on the empty graph, a player's payoff reads only its own strategy.
example (g : GraphicalGame ℕ (fun _ => ℤ)) (hg : g.graph = ⊥) (i : ℕ) (s t : ℕ → ℤ)
    (h : s i = t i) : g.payoff i s = g.payoff i t :=
  payoff_congr g i fun j hj => by
    have hji : j = i := by simpa [hg, neighborSet_bot] using hj
    subst hji
    exact h

-- A graphical game asks nothing of its strategy sets: here the only player has no strategy.
example : GraphicalGame (Fin 1) (fun _ => Empty) where
  graph := ⊥
  localPayoff i t := (t ⟨i, Set.mem_insert i _⟩).elim

-- Matching pennies: the row player wins when the two choices agree, the column player otherwise.
private def pennies : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff i σ := if σ 0 = σ 1 then (if i = 0 then 1 else -1) else (if i = 0 then -1 else 1)
  strategy_nonempty _ := ⟨true⟩

-- Read on the complete graph, matching pennies keeps its payoffs and its Nash equilibria.
example : (ofStrategicGame pennies).graph = ⊤ := rfl

example (σ : Fin 2 → Bool) (i : Fin 2) :
    (ofStrategicGame pennies).payoff i σ = pennies.payoff i σ := rfl

example (σ : Fin 2 → Bool) :
    ((ofStrategicGame pennies).toStrategicGame pennies.strategy_nonempty).IsNash σ ↔
      pennies.IsNash σ := by
  rw [toStrategicGame_ofStrategicGame]

example : ∃ g : GraphicalGame (Fin 2) (fun _ => Bool),
    g.graph = ⊤ ∧ g.toStrategicGame pennies.strategy_nonempty = pennies :=
  exists_graph_eq_top_and_toStrategicGame_eq pennies

end MathlibExt.GameTheory.GraphicalGame.Test
