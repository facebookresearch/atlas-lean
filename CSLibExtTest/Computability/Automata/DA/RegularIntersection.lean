/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.DA.RegularIntersection

open Cslib.Automata

-- Accept iff true has occurred: missing transitions leave the state unchanged.
private def hasTrue : EncodedDFA Bool := ⟨0, [1], [((0, true), 1)]⟩
private def allWords : EncodedDFA Bool := ⟨0, [0], []⟩

-- A later witness must count, even if the earlier word and the empty word are rejected.
example : regularIntersectionFinite [[false], [false, true]] hasTrue = true := by decide +kernel
example : regularIntersectionFinite [[false], [], [false, false]] hasTrue = false :=
  by decide +kernel
example : regularIntersectionFinite [[]] allWords = true := by decide +kernel
example : regularIntersectionFinite [] allWords = false := by decide +kernel

-- The positive-instance set is about existence, not acceptance of every positive word.
example : hasTrue ∈ regularIntersectionEmptiness {w | w = [false] ∨ w = [true]} :=
  ⟨[true], by decide +kernel, Or.inr rfl⟩

-- The exact automaton language matters; a word in the filter need not be accepted.
example : hasTrue ∉ regularIntersectionEmptiness ({[false]} : Language Bool) := by
  rintro ⟨w, hD, hw⟩
  have he : w = [false] := hw
  subst w
  exact (by decide +kernel : ¬ [false] ∈ hasTrue.language) hD

example : hasTrue ∉ regularIntersectionEmptiness (0 : Language Bool) := by
  rintro ⟨w, _, hw⟩
  exact hw

example : hasTrue ∈ regularIntersectionEmptiness {w | w ∈ [[false], [true]]} :=
  (regularIntersectionFinite_eq_true_iff _ _).mp (by decide +kernel)
