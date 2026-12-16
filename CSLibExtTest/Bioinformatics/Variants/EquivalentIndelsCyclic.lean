/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Variants.EquivalentIndelsCyclic

/-! # Tests for the computed UPS coordinate of DNA insertions and deletions -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace CSLibExtTest.Bioinformatics.Variants.EquivalentIndelsCyclic

open Cslib.Bioinformatics.Variants Cslib.Bioinformatics.Variants.EquivalentIndelsCyclic

-- The AC repeat has a nonmatching base on each side: G | ACACA | T.
private def ref : List (Fin 4) := [2, 0, 1, 0, 1, 0, 3]
private def alt : List (Fin 4) := [2, 0, 1, 0, 1, 0, 1, 0, 3]
private def leftIns : IndelCall (Fin 4) := ⟨.insertion, 1, [0, 1]⟩
private def rightIns : IndelCall (Fin 4) := ⟨.insertion, 6, [1, 0]⟩
private def midDel : IndelCall (Fin 4) := ⟨.deletion, 4, [1, 0]⟩

example : rightIns.alt ref = alt ∧ midDel.alt alt = ref := by decide

example : scanUPS ref rightIns = some (.insertion, [0, 1], 1, 6) := by decide

example : scanUPS alt midDel = some (.deletion, [0, 1], 1, 6) := by decide

-- Opposite alignments describe one variant; a rotation alone does not suffice outside its region.
example : leftIns.Equivalent ref rightIns :=
  (equivalent_iff_scanUPS_eq (by decide) (by decide)).mpr (by decide)

example : ¬ leftIns.Equivalent ref ⟨.insertion, 0, [1, 0]⟩ := by decide

example : ∀ q, 1 ≤ q → q ≤ 6 →
    rightIns.Equivalent ref ⟨.insertion, q, ([0, 1] : List (Fin 4)).rotate (q - 1)⟩ := by
  obtain ⟨_, _, _, placements, _⟩ := placements_of_scanUPS
    (show scanUPS ref rightIns = some (.insertion, [0, 1], 1, 6) by decide)
  intro q hq hq'
  exact (placements _).mpr ⟨rfl, hq, hq', rfl⟩

-- Crossing more than two allele lengths still gives an exact cyclic decomposition.
example : ∃ (u v : List (Fin 4)) (k : ℕ), [0, 1] = u ++ v ∧ [1, 0] = v ++ u ∧
    [0, 1, 0, 1, 0] = (List.replicate k (u ++ v)).flatten ++ u := by
  obtain ⟨_, _, _, _, stretch⟩ := placements_of_scanUPS
    (show scanUPS ref rightIns = some (.insertion, [0, 1], 1, 6) by decide)
  exact (stretch leftIns rightIns (by decide) (by decide) (by decide)).2.2

-- A full-reference deletion and an insertion into an empty reference each have just one cut.
example : scanUPS [2, 3] ⟨.deletion, 0, [2, 3]⟩ = some (.deletion, [2, 3], 0, 0) ∧
    scanUPS [] ⟨.insertion, 0, [1]⟩ = some (.insertion, [1], 0, 0) := by decide

-- In a homopolymer the range reaches both boundaries, including the cut after the last base.
example : scanUPS [0, 0] ⟨.insertion, 1, [0]⟩ = some (.insertion, [0], 0, 2) := by decide

-- Reject both a mismatched or truncated deletion and an empty or out-of-bounds insertion.
example : scanUPS ref ⟨.deletion, 1, [1, 0]⟩ = none ∧
    scanUPS ref ⟨.deletion, 6, [3, 0]⟩ = none ∧
    scanUPS ref ⟨.insertion, 0, []⟩ = none ∧ scanUPS ref ⟨.insertion, 8, [3]⟩ = none := by decide

end CSLibExtTest.Bioinformatics.Variants.EquivalentIndelsCyclic
