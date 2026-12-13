/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.RedeiPathParity

namespace RedeiPathParityTest
open Digraph.Redei MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted

private abbrev increasing (n : ℕ) := Digraph.mk' (fun x y : Fin n => decide (x < y))
private abbrev three : List (Fin 3) := [0, 1, 2]
private abbrev triangle := Digraph.mk' (fun x y : Fin 3 => decide (y = x + 1))
private abbrev five := Digraph.mk' (fun x y : Fin 5 => decide (y = x + 1 ∨ y = x + 2))

-- Reversing just the outer arc of the transitive triple changes one Hamilton
-- listing into three, not into one: the invariance is of parity, not count.
example : paths (increasing 3) three = {three} ∧
    paths triangle three = {[0, 1, 2], [1, 2, 0], [2, 0, 1]} := by decide +kernel
example : (paths triangle three).card = 3 ∧
    (paths triangle three.reverse).card = 3 ∧ [2, 1, 0] ∉ paths triangle three := by decide +kernel
example : Odd (paths triangle three).card := odd_paths _ (by unfold IsTournament; decide) _
  (by decide)
example : Odd (Nat.card {w : List (Fin 3) // w.Nodup ∧ (∀ x, x ∈ w) ∧ w.IsChain triangle.Adj}) :=
  odd_hamilton_paths triangle (by unfold IsTournament; decide)

-- Two independent evaluators agree on the regular five-vertex tournament:
-- 15 listings, three starting at each vertex. The empty and singleton paths
-- each contribute one, and two unrelated vertices have no Hamilton path.
example : (paths five (List.finRange 5)).card = 15 ∧
    ∀ a : Fin 5, completions five 4 (Finset.univ.erase a) a = 3 := by decide +kernel
example : paths (increasing 0) [] = {[]} ∧ paths (increasing 1) [0] = {[0]} := by decide +kernel
example : (paths (Digraph.mk' (fun _ _ : Fin 2 => false)) [0, 1]).card = 0 := by decide +kernel

-- A non-tournament: an oriented edge 0→2 together with the bidirected pair
-- 0↔1. Its only spanning directed path is 1,0,2; its arcwise complement
-- has odd count too. The two families need not be the same set of lists.
private abbrev mixed := Digraph.mk' (fun x y : Fin 3 =>
  decide ((x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
private abbrev missing := Digraph.mk' (fun x y : Fin 3 => !decide (mixed.Adj x y))
example : paths mixed three = {[1, 0, 2]} ∧ (paths missing three).card = 1 ∧
    paths mixed three ≠ paths missing three := by decide +kernel

-- A repeated label is not a second vertex. The increasing digraph has no loop.
example : paths (increasing 1) [0, 0] = ∅ := by decide +kernel

-- The start is not implicitly erased by the endpoint recursion. With all three vertices
-- still remaining it counts the chain 0,1,2,0, which is not a simple Hamilton listing.
example : completions triangle 3 Finset.univ 0 = 1 ∧
    completions triangle 0 {1} 0 = 0 ∧ completions triangle 1 {1} 0 = 1 := by decide +kernel

end RedeiPathParityTest
