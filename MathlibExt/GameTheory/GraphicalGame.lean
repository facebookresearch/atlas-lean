/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.GameTheory.StrategicGame

@[expose] public section

/-!
# Graphical games

In a graphical game, a player's payoff depends only on its own action and the actions of
its neighbours in a simple undirected graph. Restricting a global action profile to each
closed neighbourhood gives a strategic game. Conversely, on the complete graph each player
sees all actions, so every strategic game is represented without changing any payoff.

The definitions allow different action types for different players. No finiteness is
needed for the representation results; in the finite case the local functions are payoff
tables.

## References

* M. Kearns, "Graphical Games", *Algorithmic Game Theory*, Cambridge University Press,
  2007, §7.2, Definition 7.1 and the following remarks, p. 162.
-/

namespace MathlibExt.GameTheory

variable {ι : Type*} {S : ι → Type*}

/-- The closed neighbourhood of `i` contains `i` and all its neighbours. -/
def graphClosedNeighborhood (G : SimpleGraph ι) (i : ι) : Set ι :=
  insert i (G.neighborSet i)

@[simp] theorem mem_graphClosedNeighborhood_iff (G : SimpleGraph ι) (i j : ι) :
    j ∈ graphClosedNeighborhood G i ↔ j = i ∨ G.Adj i j := by
  simp [graphClosedNeighborhood]

/-- In the complete graph, each player's closed neighbourhood contains every player. -/
theorem mem_graphClosedNeighborhood_top (i j : ι) :
    j ∈ graphClosedNeighborhood (⊤ : SimpleGraph ι) i := by
  rw [mem_graphClosedNeighborhood_iff, SimpleGraph.top_adj]
  by_cases h : j = i
  · exact Or.inl h
  · exact Or.inr (Ne.symm h)

/-- A graphical game has a graph on the players and a payoff function for each player on
just the actions of the players in its closed neighbourhood. -/
structure GraphicalGame (ι : Type*) (S : ι → Type*) where
  /-- The graph of local interactions. -/
  graph : SimpleGraph ι
  /-- The local payoff at each player, on a profile over its closed neighbourhood. -/
  localPayoff : ∀ i, (∀ j : graphClosedNeighborhood graph i, S j) → ℝ
  /-- Every player has at least one available action. -/
  strategy_nonempty : ∀ i, Nonempty (S i)

namespace GraphicalGame

/-- Evaluate the local payoff functions at the corresponding restrictions of a global
profile, obtaining an ordinary strategic game with the same action sets. -/
def toStrategicGame (G : GraphicalGame ι S) : StrategicGame ι S where
  payoff i s := G.localPayoff i (fun j ↦ s j)
  strategy_nonempty := G.strategy_nonempty

/-- Two profiles give a player the same payoff when they agree on its closed neighbourhood. -/
theorem payoff_eq_of_eqOn_closedNeighborhood (G : GraphicalGame ι S) (i : ι)
    {s t : ∀ i, S i} (h : ∀ j ∈ graphClosedNeighborhood G.graph i, s j = t j) :
    G.toStrategicGame.payoff i s = G.toStrategicGame.payoff i t := by
  exact congrArg (G.localPayoff i) (funext fun j ↦ h j j.property)

/-- Changing the action of a player outside the closed neighbourhood of `i` does not change
player `i`'s payoff. This does not make any assertion about other players' payoffs. -/
theorem payoff_update_of_notMem_closedNeighborhood [DecidableEq ι] (G : GraphicalGame ι S)
    {i j : ι} (hj : j ∉ graphClosedNeighborhood G.graph i) (s : ∀ i, S i) (x : S j) :
    G.toStrategicGame.payoff i (Function.update s j x) = G.toStrategicGame.payoff i s := by
  apply G.payoff_eq_of_eqOn_closedNeighborhood
  intro v hv
  have hne : v ≠ j := by
    rintro rfl
    exact hj hv
  exact Function.update_of_ne hne x s

/-- Represent a strategic game on the complete graph by using its original global payoff
functions as local payoff functions on the full closed neighbourhoods. -/
def ofStrategicGame (G : StrategicGame ι S) : GraphicalGame ι S where
  graph := ⊤
  localPayoff i s := G.payoff i (fun j ↦ s ⟨j, mem_graphClosedNeighborhood_top i j⟩)
  strategy_nonempty := G.strategy_nonempty

/-- The complete-graph representation induces exactly the original strategic game. -/
@[simp] theorem toStrategicGame_ofStrategicGame (G : StrategicGame ι S) :
    (ofStrategicGame G).toStrategicGame = G := by
  cases G
  rfl

end GraphicalGame

end MathlibExt.GameTheory
