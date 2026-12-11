/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FibonacciConvexCharacters

/-! # Tests for convex leaf partitions -/

open Phylogenetics.ConvexCharacter

private def cherry : BinaryTree Unit := .node () .nil .nil

-- One state shared by both leaves, or two singleton states; the root extension is not counted.
example : characters cherry true =
    {{Block.both Block.tip Block.tip}, {Block.left Block.tip, Block.right Block.tip}} := by decide

example : characters cherry false = {{Block.both Block.tip Block.tip}} := by decide

example : ((characters cherry true).filter (fun p => p.card = 3)).card = 0 := by decide

-- Different cuts can induce exactly the same leaf partition.
example : cutPartition (.node (true, false) .nil .nil) =
    cutPartition (.node (false, true) .nil .nil) := by decide

-- On the quartet, there is exactly one convex bipartition without singleton blocks.
example : ((characters (.node () cherry cherry) false).filter (fun p => p.card = 2)).card = 1 :=
  (card_characters_noSingletons_by_states _ (by decide) 2 (by decide)).trans (by decide)

-- Two different seven-leaf shapes have eight singleton-free convex characters.
example (t u : BinaryTree Unit) (ht : t.numLeaves = 7) (hu : u.numLeaves = 7) :
    (characters t false).card = 8 ∧ (characters u false).card = 8 := by
  rw [card_characters_noSingletons, card_characters_noSingletons, ht, hu]
  decide
