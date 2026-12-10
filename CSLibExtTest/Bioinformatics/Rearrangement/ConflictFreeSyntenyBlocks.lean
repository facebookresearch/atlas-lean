/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.ConflictFreeSyntenyBlocks
public meta import CSLibExt.Bioinformatics.Rearrangement.ConflictFreeSyntenyBlocks
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-!
# Examples for conflict-free synteny blocks

These fixtures start with raw chromosome, rank and orientation data. In particular the test of
Figure 3 does not supply component labels or sizes to the conflict test.
-/

namespace CSLibExtTest.Bioinformatics.Rearrangement.Synteny

open Cslib.Bioinformatics.Rearrangement.Synteny

private def runData (n : ℕ) (positive : Bool) : Anchors (Fin n) where
  chrom := fun _ _ ↦ 0
  rank := fun t i ↦ if t && !positive then n - 1 - i.val else i.val
  forward := fun _ ↦ positive
  unique := by
    intro t i j _ he
    apply Fin.ext
    split at he <;> omega

-- Empty, singleton, threshold equality and the first nonempty block at k = 1.
#guard ((runData 0 true).blocks 1).card == 0
#guard ((runData 1 true).blocks 1).card == 0
#guard ((runData 2 true).blocks 2).card == 0
#guard ((runData 2 true).blocks 1).card == 1

private abbrev rev := runData 3 false

example : rev.Arc 1 0 1 := by decide
example : ¬rev.Arc 1 0 2 := by decide
example : rev.Arc 2 0 2 := by decide
#guard rev.Survives 2 0 2
#guard (rev.blocks 2).card == 1
#guard (rev.retained 2).Reachable 0 2

-- A negative block's smallest reference rank corresponds to the largest other rank.
private abbrev revComp := (rev.retained 2).connectedComponentMk 0

private theorem revFirst : rev.IsEnd revComp false false 0 :=
  ⟨rfl, fun _ _ ↦ Nat.zero_le _⟩

example (hb : rev.IsBlock 2 revComp) : rev.IsEnd revComp true true 0 :=
  Anchors.end_other hb revFirst

-- The shared-tail inversion in Figure 2: positive other ranks 0, 2, 1.
private def fork : Anchors (Fin 3) where
  chrom := fun _ _ ↦ 0
  rank := fun t i ↦ if t then ![0, 2, 1] i else i.val
  forward := fun _ ↦ true
  unique := by decide

#guard fork.Arc 2 0 1 ∧ fork.Arc 2 0 2
#guard fork.TypeI 2 0 1 ∧ fork.TypeI 2 0 2
#guard ¬fork.Survives 2 0 1 ∧ ¬fork.Survives 2 0 2

-- Marker 2 lies inside the reference gap 0--1. Its mate is on a different other chromosome.
-- Its original component {2,3} has size exactly two; it therefore vetoes 0--1 at k = 2.
private def crossing : Anchors (Fin 4) where
  chrom := fun t i ↦ if t && decide (2 ≤ i.val) then 1 else 0
  rank := fun t ↦ if t then ![0, 1, 0, 1] else ![0, 2, 1, 3]
  forward := fun _ ↦ true
  unique := by decide

#guard crossing.Arc 2 0 1 ∧ crossing.Arc 2 2 3
#guard ¬crossing.Arc 2 0 2
#guard ¬crossing.TypeI 2 0 1 ∧ crossing.TypeII 2 0 1
#guard crossing.TypeII 2 2 3 ∧ ¬crossing.Survives 2 0 1
#guard (crossing.blocks 2).card == 0

private def locations : Anchors.MarkerIntervals ℕ rev where
  left := fun t a ↦ 10 * rev.rank t a
  right := fun t a ↦ 10 * rev.rank t a + 3
  valid := fun _ _ ↦ Nat.le_add_right _ _
  separated := by intro t a b _ h; omega

-- Position 8 lies between marker intervals; it is still inside the physical block.
example : (0, 8) ∈ locations.span revComp false := by
  have e : (rev.retained 2).Adj 0 1 := by decide +kernel
  exact ⟨0, rfl, 1, (SimpleGraph.ConnectedComponent.sound e.reachable).symm, rfl, by decide⟩

-- The original connection through the fork does not survive simultaneous deletion.
#guard (fork.original 2).Reachable 1 2 ∧ ¬(fork.retained 2).Reachable 1 2

-- Two negative/positive runs on one chromosome pair yield two distinct genuine blocks.
private def twoRuns : Anchors (Fin 4) where
  chrom := fun _ _ ↦ 0
  rank := fun t i ↦ if t then ![1, 0, 2, 3] i else i.val
  forward := fun i ↦ decide (2 ≤ i.val)
  unique := by decide

#guard (twoRuns.blocks 1).card == 2
#guard twoRuns.Survives 1 0 1 ∧ twoRuns.Survives 1 2 3
#guard ¬(twoRuns.retained 1).Reachable 1 2

end CSLibExtTest.Bioinformatics.Rearrangement.Synteny
