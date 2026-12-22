/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.KruskalLayerCount

open SimpleGraph.KruskalLayers Finset

namespace KruskalLayerCountTest

-- Two disjoint triangles at cost zero. Four costly bridge labels run between
-- them; contraction turns those four labels into parallel edges. The final
-- label 10 becomes a loop even though its original endpoints are distinct.
private def left : Fin 11 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0, 1, 2, 0, 0]
private def right : Fin 11 → Fin 6 := ![1, 2, 0, 4, 5, 3, 3, 4, 5, 4, 2]
private def weight (e : Fin 11) : ℕ := if e.val < 6 then 0 else 1000000

example : (choices left right weight univ 0).card = 9 := by decide +kernel
example : choices left right weight univ 1000000 = {{6}, {7}, {8}, {9}} := by decide +kernel
example : choices left right weight univ 1 = {∅} := by decide +kernel
example : treeCount left right weight univ = 36 := by decide +kernel
example : Nat.card {F // MinimumTree left right weight univ F} = 36 := by
  rw [← treeCount_eq]; decide +kernel

-- Three cheap, disjoint edges. In the quotient the three pairs of contracted
-- vertices have respectively 2, 3 and 1 connecting labels, hence 2*3+2*1+3*1=11.
private def u : Fin 9 → Fin 6 := ![0, 2, 4, 0, 1, 2, 3, 2, 0]
private def v : Fin 9 → Fin 6 := ![1, 3, 5, 2, 3, 4, 5, 5, 4]
private def tier (e : Fin 9) : ℕ := if e.val < 3 then 1 else 9
example : (choices u v tier univ 1).card = 1 ∧ (choices u v tier univ 9).card = 11 := by
  decide +kernel
example : treeCount u v tier univ = 11 := by decide +kernel

-- Four labeled edges on two vertices: the self-loop is free, two parallel edges
-- of opposite orientation tie, and the remaining parallel edge costs more.
private def a : Fin 4 → Fin 2 := ![0, 0, 1, 0]
private def b : Fin 4 → Fin 2 := ![0, 1, 0, 1]
private def costOf : Fin 4 → ℕ := ![0, 4, 4, 5]
example : choices a b costOf univ 0 = {∅} ∧ choices a b costOf univ 4 = {{1}, {2}} ∧
    choices a b costOf univ 5 = {∅} := by decide +kernel
example : treeCount a b costOf univ = 2 := by decide +kernel

-- Isolated vertices: one spanning forest, but no tree. An isolated singleton,
-- on the other hand, has exactly one spanning tree, the empty edge set.
example : count a b costOf {0} = 1 ∧ treeCount a b costOf {0} = 0 := by decide +kernel
example : treeCount (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => 0) (fun _ => 17) univ = 1 := by
  decide +kernel

-- Distinct weights: of the three edges of a triangle, only the two lighter ones occur.
private def x : Fin 3 → Fin 3 := ![0, 1, 2]
private def y : Fin 3 → Fin 3 := ![1, 2, 0]
example : treeCount x y Fin.val univ = 1 ∧ choices x y Fin.val univ 2 = {∅} := by decide +kernel

-- Count with all costs removed: there are three labels joining 0 and 1.
-- Grounding at either vertex has cofactor 3, not the 1 of the simple shape.
private lemma pairConnected : (graph a b univ).Connected := by
  have adj : (graph a b univ).Adj 0 1 := ⟨⟨1, mem_univ _, rfl⟩, by decide⟩
  refine ⟨fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact .refl _ | exact adj.reachable | exact adj.symm.reachable

example (root : Fin 2) : cofactor a b univ root = 3 := by
  rw [cofactor_eq a b univ root pairConnected]
  have equiv : {F // Minimum a b (fun _ => 0) univ F} ≃ {F // Forest a b univ F} :=
    Equiv.subtypeEquivRight fun _ => ⟨And.left, fun h => ⟨h, fun _ _ => by simp [cost]⟩⟩
  have tested : count a b (fun _ => 0) univ = 3 := by decide +kernel
  rw [count_eq, Nat.card_congr equiv] at tested; exact_mod_cast tested

-- At the strict threshold 1,000,000 the two triangles are still separate.
-- Their nine forests omit the four top-layer bridge choices of the full input.
example : let L := lighter weight (univ : Finset (Fin 11)) 1000000
    count left right weight L = 9 ∧ treeCount left right weight L = 0 := by decide +kernel

-- A merely nondecreasing reweighting can introduce new minimizers by creating ties.
example : treeCount x y Fin.val univ = 1 ∧ treeCount x y (fun _ => 0) univ = 3 := by
  decide +kernel

-- Nat.card is not an infinite cardinal: on infinitely many isolated vertices
-- componentNumber returns zero, even though 0 and 1 belong to different components.
example : let G := graph (fun _ : Unit => (0 : ℕ)) (fun _ => 1) ∅
    componentNumber (fun _ : Unit => (0 : ℕ)) (fun _ => 1) ∅ = 0 ∧
      G.connectedComponentMk 0 ≠ G.connectedComponentMk 1 := by
  classical
  let G := graph (fun _ : Unit => (0 : ℕ)) (fun _ => 1) ∅
  have empty : G = ⊥ := by simp [G, graph]
  have inj : Function.Injective G.connectedComponentMk := by
    intro u v h
    have reach := SimpleGraph.ConnectedComponent.exact h
    rw [empty] at reach
    exact SimpleGraph.reachable_bot.mp reach
  let _ : Infinite G.ConnectedComponent := Infinite.of_injective G.connectedComponentMk inj
  exact ⟨Nat.card_eq_zero_of_infinite, fun h => (by decide : (0 : ℕ) ≠ 1) (inj h)⟩

end KruskalLayerCountTest
