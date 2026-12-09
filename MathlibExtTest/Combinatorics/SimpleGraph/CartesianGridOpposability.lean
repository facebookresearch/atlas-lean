/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.SimpleGraph.CartesianGridOpposability
import MathlibExt.GameTheory.SnortAlmostOppositionStrategy
import MathlibExt.GameTheory.SnortOppositionStrategy

open MetaMathlibExt

-- Adjacent vertices differ by one in exactly one coordinate: no diagonal steps, jumps or loops.
example : (cartesianGrid (k := 2) fun _ => 3).Adj ![0, 0] ![0, 1] := by decide

example : (cartesianGrid (k := 2) fun _ => 3).Adj ![1, 2] ![0, 2] := by decide

example : ¬ (cartesianGrid (k := 2) fun _ => 3).Adj ![0, 0] ![1, 1] := by decide

example : ¬ (cartesianGrid (k := 2) fun _ => 3).Adj ![0, 0] ![0, 2] := by decide

example : ¬ (cartesianGrid (k := 2) fun _ => 3).Adj ![1, 1] ![1, 1] := by decide

example : (cartesianGrid (k := 3) fun _ => 2).Adj ![0, 1, 1] ![1, 1, 1] := by decide

example : ¬ (cartesianGrid (k := 3) fun _ => 2).Adj ![0, 0, 1] ![1, 1, 1] := by decide

-- `cartesianGrid_adj` names the coordinate that changes.
example : (cartesianGrid (k := 2) fun _ => 3).Adj ![2, 1] ![1, 1] :=
  cartesianGrid_adj.mpr ⟨0, Or.inr (by decide), by decide⟩

-- The second player wins Snort on an opposable graph and the first player on an almost
-- opposable one, so a finite graph is not both.
private theorem not_isOpposable_of_isAlmostOpposable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsAlmostOpposable G) : ¬ IsOpposable G := by
  intro h'
  have hfirst := snortFirstPlayerWins_of_isAlmostOpposable G h
  have hsecond := snortSecondPlayerWins_of_isOpposable G h'
  rw [SnortFirstPlayerWins] at hfirst
  rw [SnortSecondPlayerWins, hfirst] at hsecond
  contradiction

-- Two even sides: `P₂ □ P₂`, the 4-cycle, is opposable and not almost opposable.
example : IsOpposable (cartesianGrid (k := 2) fun _ => 2) :=
  (cartesianGrid_opposability (by decide) _ fun _ => by decide).2 (by decide)

example : ¬ IsAlmostOpposable (cartesianGrid (k := 2) fun _ => 2) := fun h => by
  have := (cartesianGrid_opposability (by decide) _ fun _ => by decide).1.1 h
  revert this
  decide

-- No even side: `P₃ □ P₃` is almost opposable and not opposable.
example : IsAlmostOpposable (cartesianGrid (k := 2) fun _ => 3) :=
  (cartesianGrid_opposability (by decide) _ fun _ => by decide).1.2 (by decide)

example : ¬ IsOpposable (cartesianGrid (k := 2) fun _ => 3) :=
  not_isOpposable_of_isAlmostOpposable _
    ((cartesianGrid_opposability (by decide) _ fun _ => by decide).1.2 (by decide))

-- One even side: `P₂ □ P₃` is almost opposable and not opposable.
example : IsAlmostOpposable (cartesianGrid ![2, 3]) :=
  (cartesianGrid_opposability (by decide) _ (by decide)).1.2 (by decide)

example : ¬ IsOpposable (cartesianGrid ![2, 3]) :=
  not_isOpposable_of_isAlmostOpposable _
    ((cartesianGrid_opposability (by decide) _ (by decide)).1.2 (by decide))

-- The same two conclusions without `cartesianGrid_opposability`, by searching the game tree:
-- the second player wins Snort on the 4-cycle, so it is not almost opposable, and the first
-- player wins Snort on `P₂ □ P₃`, so it is not opposable.
example : ¬ IsAlmostOpposable (cartesianGrid (k := 2) fun _ => 2) := fun h => by
  have hsecond : SnortSecondPlayerWins (cartesianGrid (k := 2) fun _ => 2) := by
    unfold SnortSecondPlayerWins
    decide
  have hfirst := snortFirstPlayerWins_of_isAlmostOpposable _ h
  rw [SnortFirstPlayerWins] at hfirst
  rw [SnortSecondPlayerWins, hfirst] at hsecond
  contradiction

example : ¬ IsOpposable (cartesianGrid ![2, 3]) := fun h => by
  have hfirst : SnortFirstPlayerWins (cartesianGrid ![2, 3]) := by
    unfold SnortFirstPlayerWins
    decide
  have hsecond := snortSecondPlayerWins_of_isOpposable _ h
  rw [SnortFirstPlayerWins] at hfirst
  rw [SnortSecondPlayerWins, hfirst] at hsecond
  contradiction

-- Paths, `k = 1`: at most one side length is even, so every path on at least one vertex is
-- almost opposable and not opposable.
example : IsAlmostOpposable (cartesianGrid (k := 1) fun _ => 1) :=
  (cartesianGrid_opposability (by decide) _ fun _ => by decide).1.2 (by decide)

example : IsAlmostOpposable (cartesianGrid (k := 1) fun _ => 4) :=
  (cartesianGrid_opposability (by decide) _ fun _ => by decide).1.2 (by decide)

example : ¬ IsOpposable (cartesianGrid (k := 1) fun _ => 2) :=
  not_isOpposable_of_isAlmostOpposable _
    ((cartesianGrid_opposability (by decide) _ fun _ => by decide).1.2 (by decide))

example : ¬ IsOpposable (cartesianGrid (k := 1) fun _ => 5) :=
  not_isOpposable_of_isAlmostOpposable _
    ((cartesianGrid_opposability (by decide) _ fun _ => by decide).1.2 (by decide))

-- Three dimensions: two even sides give an opposable grid that is not almost opposable, and one
-- even side an almost opposable grid.
example : IsOpposable (cartesianGrid ![2, 4, 3]) :=
  (cartesianGrid_opposability (by decide) _ (by decide)).2 (by decide)

example : ¬ IsAlmostOpposable (cartesianGrid ![2, 4, 3]) := fun h => by
  have := (cartesianGrid_opposability (by decide) _ (by decide)).1.1 h
  revert this
  decide

example : IsAlmostOpposable (cartesianGrid ![3, 4, 5]) :=
  (cartesianGrid_opposability (by decide) _ (by decide)).1.2 (by decide)

-- Positive side lengths are needed: a side of length 0 leaves no vertices, so this grid is not
-- almost opposable, although at most one of its side lengths is even.
example : ¬ IsAlmostOpposable (cartesianGrid (k := 1) fun _ => 0) := fun ⟨u, _⟩ => (u 0).elim0

example : (Finset.univ.filter fun i : Fin 1 => Even ((fun _ => 0) i)).card ≤ 1 := by decide
