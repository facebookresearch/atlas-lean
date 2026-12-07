/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AtomTransferPathway

/-! Tests for direction, group selection, coverage thresholds, and the strict group budget. -/

open CSLibExt.Complexity.NPComplete.AtomTransferPathway
open MetaMathlibExt.BitstringEncoding

namespace AtomTransferPathwayTest

private def groups : Bool → List (ℕ × ℕ)
  | false => [(0, 1)]
  | true => [(1, 2)]

private theorem zeroReached (choice : Finset Bool) : Reaches groups choice {0} (0 : ℕ) :=
  reaches_seed _ _ (by decide)

private theorem oneReached : Reaches groups {false} {0} (1 : ℕ) :=
  reaches_step (zeroReached _) (step_of_mem (i := false) (by decide) (by decide))

-- A path can use edges from different selected groups, in their directed order.
example : Reaches groups {false, true} {0} (2 : ℕ) := by
  have h₁ : Reaches groups {false, true} {0} (1 : ℕ) :=
    reaches_step (zeroReached _) (step_of_mem (i := false) (by decide) (by decide))
  exact reaches_step h₁ (step_of_mem (i := true) (by decide) (by decide))

private theorem twoNotReached : ¬ Reaches groups {false} {0} (2 : ℕ) := by
  intro h
  have inClosed := h.mem_of_closed (C := ({0, 1} : Set ℕ)) (by simp) (by
    intro u v _ he
    obtain ⟨i, hi, h⟩ := step_iff.mp he
    have hi' : i = false := Finset.mem_singleton.mp hi
    subst i
    have h' : (u, v) = (0, 1) := by simpa [groups] using h
    have hv : v = 1 := congrArg Prod.snd h'
    rw [hv]
    simp)
  simp at inClosed

-- Choosing only the first group reaches exactly one of the two targets.
private theorem coveredFirst : covered groups {false} {0} {1, 2} = ({1} : Finset ℕ) := by
  ext x
  rw [mem_covered]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rfl
    · exact (twoNotReached h).elim
  · rintro rfl
    exact ⟨Or.inl rfl, oneReached⟩

example : CoversAtLeast groups {false} {0} ({1, 2} : Finset ℕ) 1 2 := by
  rw [coversAtLeast_iff, coveredFirst]
  decide

example : ¬ CoversAtLeast groups {false} {0} ({1, 2} : Finset ℕ) 2 3 := by
  rw [coversAtLeast_iff, coveredFirst]
  decide

-- The strict budget rejects selecting one group when the budget itself is one.
private def graph : GraphInput := (2, [[(0, 1)]], [0], [1])

example : completeMatchingDec (bitEncode (graph, 2)) = true := by
  apply (completeMatchingDec_bitEncode_iff graph 2).mpr
  refine ⟨by decide, by decide, (feasible_iff graph 2 1 1).mpr ?_⟩
  let i : Fin graph.2.1.length := ⟨0, by decide⟩
  refine ⟨{i}, by decide, (coversAtLeast_one_iff _ _ _ _).mpr ?_⟩
  intro v hv
  have hv' : v = 1 := by simpa [graph] using hv
  subst v
  exact reaches_step (reaches_seed _ _ (by decide : 0 ∈ graph.2.2.1.toFinset))
    (step_of_mem (i := i) (by decide) (by decide))

example : ¬ GroupsAreMatchings (3, [[(0, 1), (1, 2)]], [0], [2]) := by decide

private theorem notFeasibleOne : ¬ Feasible graph 1 1 1 := by
  intro h
  obtain ⟨choice, hcard, hcover⟩ := (feasible_iff graph 1 1 1).mp h
  have empty : choice = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [empty] at hcover
  have hreach := (coversAtLeast_one_iff _ _ _ _).mp hcover 1 (by decide)
  exact (by decide : ¬ 1 ∈ graph.2.2.1.toFinset) ((reaches_empty_iff _ _ _).mp hreach)

-- Encodings with a zero denominator are rejected independently of path feasibility.
example : thresholdDec (bitEncode (graph, 2, 0, 0)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact (by decide : ¬ 0 < (0 : ℕ)) ((thresholdDec_bitEncode_iff graph 2 0 0).mp h).2.1

-- The strict budget admits only the no-solution response here.
example {output : List Bool} (h : CompleteMatchingOutput (bitEncode (graph, 1)) output) :
    output = [false] := by
  rw [CompleteMatchingOutput, bitDecode_bitEncode] at h
  rcases h with ⟨hout, _⟩ | ⟨_, s, _, _, _, _, hqual, _⟩
  · exact hout
  · exact (notFeasibleOne ((feasible_iff graph 1 1 1).mpr ⟨s, hqual⟩)).elim

private def parallelGroups : GraphInput := (2, [[(0, 1)], [(0, 1)]], [0], [1])

private theorem parallelSelectionCovers {s : Finset (Fin parallelGroups.2.1.length)}
    {i : Fin parallelGroups.2.1.length} (hi : i ∈ s) :
    CoversAtLeast parallelGroups.2.1.get s parallelGroups.2.2.1.toFinset
      parallelGroups.2.2.2.toFinset 1 1 := by
  apply (coversAtLeast_one_iff _ _ _ _).mpr
  intro v hv
  have h1 : v = 1 := by simpa [parallelGroups] using hv
  subst v
  have he : ∀ j : Fin parallelGroups.2.1.length,
      (0, 1) ∈ parallelGroups.2.1.get j := by decide
  exact reaches_step (reaches_seed _ _ (by decide : 0 ∈ parallelGroups.2.2.1.toFinset))
    (step_of_mem (i := i) hi (he i))

private theorem singletonQualifies (i : Fin parallelGroups.2.1.length) {budget : ℕ}
    (h : 1 < budget) : SelectionQualifies parallelGroups budget 1 1 {i} :=
  ⟨by simpa using h, parallelSelectionCovers (i := i) (by simp)⟩

-- Both groups fit budget three and cover the target, but a one-group choice already suffices.
example :
    SelectionQualifies parallelGroups 3 1 1 Finset.univ ∧
      ¬ CompleteMatchingOutput (bitEncode (parallelGroups, 3))
        (true :: bitEncode ([0, 1] : List ℕ)) := by
  let i : Fin parallelGroups.2.1.length := ⟨0, by decide⟩
  refine ⟨⟨by decide, parallelSelectionCovers (i := i) (Finset.mem_univ i)⟩, ?_⟩
  intro h
  rw [CompleteMatchingOutput, bitDecode_bitEncode] at h
  rcases h with ⟨hf, _⟩ | ⟨labels, selection, hout, _, _, hlabels, _, hmin⟩
  · cases hf
  · have ht : labels = [0, 1] := by
      simpa only [bitDecode_bitEncode, Option.some.injEq] using
        congrArg (bitDecode (α := List ℕ)) (List.cons.inj hout).2.symm
    have hc := hlabels.length_eq_card
    have hle := hmin {i} (singletonQualifies i (by decide))
    simp [ht] at hc
    simp at hle
    omega

-- Equal edge lists at two indices must both appear as separate singleton selections.
example {output : List Bool}
    (h : ThresholdEnumerationOutput (bitEncode (parallelGroups, 2, 1, 1)) output) :
    ∃ answers : List (List ℕ),
      output = (!answers.isEmpty) :: bitEncode answers ∧
      (∃ labels ∈ answers, EncodesSelection labels
        ({⟨0, by decide⟩} : Finset (Fin parallelGroups.2.1.length))) ∧
      (∃ labels ∈ answers, EncodesSelection labels
        ({⟨1, by decide⟩} : Finset (Fin parallelGroups.2.1.length))) := by
  rw [ThresholdEnumerationOutput, bitDecode_bitEncode] at h
  rcases h with ⟨_, hbad⟩ | ⟨_, _, _, answers, hout, _, _, hcomplete⟩
  · exact (hbad ⟨by decide, by decide, by decide⟩).elim
  · exact ⟨answers, hout, hcomplete _ (singletonQualifies ⟨0, by decide⟩ (by decide)),
      hcomplete _ (singletonQualifies ⟨1, by decide⟩ (by decide))⟩

end AtomTransferPathwayTest
