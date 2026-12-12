/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MajorityRulePlusSupertree

open Finset Phylogenetics.MajorityRulePlus Cslib.Bioinformatics.Phylogenetics.Splits

/-! The input quartet omits the fifth taxon. Its local anchor is on the opposite side
from the plenary anchor, so only the reversed orientation witnesses the display. -/

private def quartet : InputTree (Fin 5) where
  leaves := {0, 1, 2, 3}
  anchor := 1
  splits := {{0, 3}}
  valid := by unfold IsTreeOn Compatible; decide

example : Represents 0 {{1, 2}} quartet := by
  simp [Represents, IsTreeOn, Displays, Compatible, quartet]
  decide

example : Represents 0 {{1, 2, 4}} quartet := by
  simp [Represents, IsTreeOn, Displays, Compatible, quartet]
  decide

example : ¬ Represents 0 {{1, 3}} quartet := by
  simp [Represents, IsTreeOn, Displays, Compatible, quartet]
  decide

example : ¬ Represents 0 ∅ quartet := by
  simp [Represents, IsTreeOn, Displays, Compatible, quartet]

private def specialist : Bool → Finset (Finset (Fin 4))
  | false => {{1, 2}}
  | true => ∅

private theorem specialist_valid (i : Bool) : IsTreeOn univ 0 (specialist i) := by
  cases i <;> unfold IsTreeOn Compatible specialist <;> decide

/-! A star and a resolved quartet have no ordinary majority split. The star does not contradict
its partner, so the same split survives (+) consensus. -/

example : ({1, 2} : Finset (Fin 4)) ∉ strictMajority specialist := by decide

example : ({1, 2} : Finset (Fin 4)) ∈
    majorityPlus 0 (plenaryProfile 0 specialist specialist_valid) := by
  classical
  rw [(majorityPlus_plenary 0 specialist specialist_valid).1]
  have h : Compatible ({1, 2} : Finset (Fin 4)) {1, 2} := by unfold Compatible; decide
  simp only [supportedSplits, mem_filter, mem_univ, true_and]
  apply lt_of_le_of_lt (b := 0)
  · apply le_of_eq
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _
    cases i <;> simp [specialist, h]
  · exact card_pos.mpr ⟨false, mem_filter.mpr ⟨mem_univ _, by decide⟩⟩
