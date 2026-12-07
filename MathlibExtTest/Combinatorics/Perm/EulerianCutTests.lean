/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Perm.EulerianCuts

/-!
# Cut multisets of the three-letter reversal

The reversal has descent boundaries `{1,2}`. Its only compatible size-two cut multiset is
`{1,2}`; no size-one cut multiset contains both boundaries. The binomial formula gives one
and zero, respectively.
-/

noncomputable section

namespace ReversalCutTests

open Equiv.Perm

private def reversal : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private theorem boundaries : descentBoundaries reversal = ({1, 2} : Finset (Fin 4)) := by
  unfold descentBoundaries descentPositions
  decide

private def cuts : Sym (Fin 4) 2 := ⟨↑([1, 2] : List (Fin 4)), rfl⟩

example : descentBoundaries reversal = ({1, 2} : Finset (Fin 4)) := boundaries

example (s : Sym (Fin 4) 2) : (descentBoundaries reversal).val ≤ s.val ↔ s = cuts := by
  constructor
  · intro hs
    have h : (descentBoundaries reversal).val = s.val :=
      Multiset.eq_of_le_of_card_le hs (by rw [s.property, boundaries]; decide)
    apply Subtype.ext
    rw [← h, boundaries]
    decide
  · rintro rfl
    rw [boundaries]
    decide

example (s : Sym (Fin 4) 1) : ¬ (descentBoundaries reversal).val ≤ s.val := by
  intro hs
  have h := Multiset.card_le_card hs
  rw [s.property, boundaries] at h
  have hcard : ({1, 2} : Finset (Fin 4)).val.card = 2 := by decide
  rw [hcard] at h
  omega

example : Fintype.card (CompatibleEulerianCuts reversal 2) = 1 := by
  rw [card_compatibleEulerianCuts]
  decide

example : Fintype.card (CompatibleEulerianCuts reversal 1) = 0 := by
  rw [card_compatibleEulerianCuts]
  decide

end ReversalCutTests
