/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.RootedTreePebbling
import Mathlib.Data.List.Sort
import Mathlib.Data.Fin.VecNotation

open SimpleGraph SimpleGraph.TreePebbling

-- Three rootward paths: 3--2--1--0, 4--1, 6--5--0. A wrong continuation at 1 gives
-- [2,2,2] instead of [3,2,1], and would underestimate the threshold by two pebbles.
private def par : Fin 7 → Fin 7 := ![0, 0, 1, 2, 1, 0, 5]
private def depth : Fin 7 → ℕ := ![0, 1, 2, 3, 2, 1, 2]
private def T := fromParent (0 : Fin 7) par depth (by decide +kernel) (by decide +kernel)
private def P := optimal T
private def bad : Partition T where
  prev v := if v = 1 then some 4 else if v = 2 then some 3 else if v = 5 then some 6 else none
  stop := by decide +kernel
  child := by decide +kernel

private lemma sortedEnds {Q : Partition T} (xs : List (Fin 7)) (nd : xs.Nodup)
    (sorted : xs.Pairwise (· ≤ ·)) (ends : Q.ends = xs.toFinset) : Q.ends.sort (· ≤ ·) = xs := by
  rw [ends]; exact (List.toFinset_sort _ nd).mpr sorted

private theorem lengths : P.lengths = [3, 2, 1] := by
  rw [← lengthList_spec, lengthList,
    sortedEnds [1, 4, 5] (by decide) (by decide) (by decide +kernel)]
  exact List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_mergeSort' ..) (by decide)
    ((List.mergeSort_perm ..).trans (by decide +kernel))

example : ¬bad.Maximum := by
  have l : bad.lengths = [2, 2, 2] := by
    rw [← lengthList_spec, lengthList,
    sortedEnds [1, 2, 5] (by decide) (by decide) (by decide +kernel)]
    exact List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_mergeSort' ..) (by decide)
      ((List.mergeSort_perm ..).trans (by decide +kernel))
  intro max; rcases max P with eq | lt
  · simp [lengths, l] at eq
  · rw [lengths, l] at lt; exact (by decide : ¬List.Lex (· < ·) [3, 2, 1] [2, 2, 2]) lt

example : number T.graph T.root 1 = 12 ∧ number T.graph T.root 2 = 20 := by
  constructor
  · rw [number_eq (optimal_spec T) 0, show (optimal T).lengths = _ from lengths]; decide +kernel
  · rw [number_eq (optimal_spec T) 1, show (optimal T).lengths = _ from lengths]; decide +kernel

-- The sharp 11-pebble distribution: seven on 3, one on 4, three on 6. Adding a pebble at
-- the short leaf 4 lets its carry combine with the one from 3. Individual child remainders
-- cannot be pooled before crossing their own parent edges.
private def stuck : Fin 7 → ℕ := ![0, 0, 0, 7, 1, 0, 3]
example : mass stuck = 11 ∧ ¬CanDeliver T.graph T.root stuck 1 ∧
    CanDeliver T.graph T.root (stuck + fun x => if x = 4 then 1 else 0) 1 := by
  simp only [capacity_spec]; decide +kernel

private def single := fromParent (0 : Fin 1) id (fun _ => 0) rfl (by decide +kernel)
example : waste single = 0 ∧ capacity single (fun _ => 3) 0 = 3 := by decide +kernel

-- An additional eight pebbles at the deepest leaf still leave the two-pebble demand
-- one short of its threshold. One more pebble there produces the second delivery.
private def more (k : ℕ) : Fin 7 → ℕ := stuck + fun x => if x = 3 then k else 0
example : mass (more 8) = 19 ∧ ¬CanDeliver T.graph T.root (more 8) 2 ∧
    CanDeliver T.graph T.root (more 9) 2 := by simp only [capacity_spec]; decide +kernel

-- The arbitrary-tree theorem accepts multiple demand without unfolding the rooted frame.
example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (t : G.IsTree) (r : V)
    (P : Partition (rootAt t r)) (h : P.Maximum) :
    number G r 2 = (P.lengths.map (fun n => 2 ^ n - 1)).sum +
      2 ^ (rootAt t r).height r + 1 := by simpa using number_tree_many t r h 1
