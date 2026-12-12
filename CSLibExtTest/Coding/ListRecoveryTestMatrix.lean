/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ListRecoveryTestMatrix
import Mathlib.Tactic

namespace ListRecoveryTestMatrixTest

open Cslib.CodingTheory Cslib.CodingTheory.ListRecoveryTests Finset

private abbrev Word := Fin 2 → Bool
private def lo : Word := ![false,false]
private def mid : Word := ![false,true]
private def hi : Word := ![true,true]
private def C : Finset Word := {lo,mid,hi}
private def S : Finset Word := {lo,hi}

-- A two-item input activates both symbols at both coordinates. Thus a third word can
-- survive every test even though every system of lists admits at most three codewords.
private lemma recover : IsListRecoverable C 0 2 3 := by
  rw [isListRecoverable_zero_iff]
  decide +kernel

example : IsListRecoverable C 0 2 3 ∧ Disjoint S {mid} ∧ S.card + ({mid} : Finset Word).card = 3 ∧
    ¬ ∃ r : Fin 2 × Bool, (∀ v ∈ S, symbolTest r v = false) ∧ symbolTest r mid = true := by
  exact ⟨recover, by decide, by decide, by decide⟩

-- A four-word binary code with singleton coordinate lists is uniquely recoverable. The
-- matrix theorem produces a row separating the extra column from the single true column.
example : ∃ r, symbolTest r lo = false ∧ symbolTest r hi = true := by
  let U := (univ : Finset Word)
  have hun : IsListRecoverable U 0 1 1 := by
    rw [isListRecoverable_zero_iff]; decide +kernel
  obtain ⟨r,hr,w,hw,hh⟩ := exists_separating_symbolTest U {lo} {hi} hun
    (by simp [U]) (by simp [U]) (by simp) (by decide) (by simp)
  simp only [mem_singleton] at hw
  exact ⟨r, hr lo (mem_singleton_self _), hw ▸ hh⟩

end ListRecoveryTestMatrixTest
