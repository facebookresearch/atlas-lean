/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FibonacciConvexCharacters

/-! # Tests for convex leaf partitions without singleton states -/

open Phylogenetics.ConvexCharacter
open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

private def cherry : BinaryTree Unit := .node () .nil .nil
private def labeledCherry : PlaneTree Bool := .node (.leaf false) (.leaf true)

example : nonSingletonCharacters cherry = {{Block.both Block.tip Block.tip}} := by decide

-- Even with singleton blocks allowed, three states cannot occur on two taxa.
example : convexColoringCount labeledCherry 3 = 0 := by
  classical
  unfold convexColoringCount
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  intro F
  have h := F.1.card_parts_le_card
  have hn : (leafFinset labeledCherry).card = 2 := by decide
  rw [F.2.1, hn] at h
  exact (by decide : ¬3 ≤ 2) h

-- Different cuts can induce exactly the same leaf partition.
example : cutPartition (.node (true, false) .nil .nil) =
    cutPartition (.node (false, true) .nil .nil) := by decide

-- Corollary 2 compares the two four-taxon singleton-free partitions with the canonical
-- unrestricted count on the two labeled leaves. Exactly one has two states.
example : (nonSingletonCharacters (.node () cherry cherry)).card =
    convexColoringTotal labeledCherry :=
  card_noSingletons_eq_of_twice _ _ (by decide) (by decide)

example : ((nonSingletonCharacters (.node () cherry cherry)).filter (fun p => p.card = 2)).card =
    convexColoringCount labeledCherry 2 :=
  card_noSingletons_by_states_eq_of_twice _ _ (by decide) (by decide) 2 (by decide) (by decide)

example : ((nonSingletonCharacters (.node () cherry cherry)).filter
    (fun p => p.card = 2)).card = 1 :=
  (card_characters_noSingletons_by_states _ (by decide) 2 (by decide)).trans (by decide)

-- Two different seven-leaf shapes have eight singleton-free convex characters.
example (t u : BinaryTree Unit) (ht : t.numLeaves = 7) (hu : u.numLeaves = 7) :
    (nonSingletonCharacters t).card = 8 ∧ (nonSingletonCharacters u).card = 8 := by
  rw [card_characters_noSingletons, card_characters_noSingletons, ht, hu]
  decide
