/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.PenroseIntervals

open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Kruskal.Penrose Finset

-- Triangle with two copies of 0--1 and a loop at 2. Numerical sorting weights are tied;
-- the labels are different. The weights used in the generating polynomial are unrelated.
private abbrev a : WeightedEdge 3 := ⟨0, 0, 1, 1⟩
private abbrev b : WeightedEdge 3 := ⟨1, 1, 2, 1⟩
private abbrev c : WeightedEdge 3 := ⟨2, 0, 2, 1⟩
private abbrev d : WeightedEdge 3 := ⟨3, 0, 1, 1⟩
private abbrev loop : WeightedEdge 3 := ⟨4, 2, 2, 1⟩
private abbrev L := [a, b, c, d, loop]
private abbrev T : Finset (WeightedEdge 3) := {a, b}
private abbrev w (e : WeightedEdge 3) : ℤ := [2, 3, 5, 7, 11][e.ordinal]?.getD 0
example : active L T = {c, d, loop} ∧ active [c, d, loop, a, b] T = {loop} := by decide +kernel
example : selected L {a, b, d, loop} = T ∧ selected L {b, d, loop} = {b, d} := by decide +kernel
example : ((connectedSets L).filter fun A => selected L A = T).card = 8 := by
  rw [fiber_card (by decide) (by decide +kernel)]; decide +kernel
example : (trees L).card = 5 ∧ (connectedSets L).card = 20 := by decide +kernel
example : ([2, 3, 4, 5] : List ℕ).map (fun k =>
    ((connectedSets L).filter fun A => A.card = k).card) =
    [5, 9, 5, 1] := by decide +kernel
example : (∑ A ∈ connectedSets L, ∏ e ∈ A, w e) = 6528 := by
  rw [tree_graph (by decide : L.Nodup)]; decide +kernel
-- Each of four nonloop copies is independently present or absent. The loop state is
-- fixed to absent (present-weight zero), and there are ten ways to connect all vertices.
example : (∑ A ∈ connectedSets L, (∏ e ∈ A, if e = loop then 0 else (1 : ℕ)) *
    ∏ _e ∈ L.toFinset \ A, 1) = 10 := by rw [reliability (by decide : L.Nodup)]; decide +kernel
-- A loop is always active, so the alternating sum vanishes; after deleting the loop,
-- exactly two of the spanning trees have no active edges.
example : (∑ A ∈ connectedSets L, (-1 : ℤ) ^ A.card) = 0 := by
  rw [alternating (by decide : L.Nodup)]; decide +kernel
example : ((trees [a, b, c, d]).filter fun s => (active [a, b, c, d] s).card = 0).card = 2 := by
  decide +kernel
-- An edge with malformed endpoints does not renumber the remaining edges.
private abbrev raw : Graph 3 := ⟨[⟨0, 1, 0⟩, ⟨0, 8, 0⟩, ⟨1, 2, 1⟩, ⟨0, 2, 1⟩]⟩
example : ((orderedEdges raw).map WeightedEdge.ordinal, (kruskal raw).map WeightedEdge.ordinal) =
    ([0, 2, 3], [0, 2]) := by
  have sorted : orderedEdges raw = validEdges raw := List.mergeSort_of_pairwise (by decide +kernel)
  rw [kruskal, sorted]; decide +kernel
example : selected (orderedEdges raw) (orderedEdges raw).toFinset = (kruskal raw).toFinset :=
  select_all raw
example : (connectedSets ([] : List (WeightedEdge 0))).card = 0 ∧
    (trees ([] : List (WeightedEdge 1))).card = 1 ∧
    (connectedSets ([] : List (WeightedEdge 2))).card = 0 := by decide +kernel
