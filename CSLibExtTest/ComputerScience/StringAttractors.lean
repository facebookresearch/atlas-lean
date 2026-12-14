/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.StringAttractors

/-!
# Tests for the lower bounds on string attractors

The string `010` has two distinct letters, so no single position is a string attractor of it, and
the empty set is a string attractor of no nonempty string.
-/

open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor
open WantedExt.ComputerScience.StringAttractors

namespace CSLibExtTest.ComputerScience.StringAttractors

example : substring [0, 1, 0] 1 1 = [1] := substring_self (by decide)

example : (substring [0, 1, 0] 0 2).length = 3 := length_substring (by decide)

example (x : ℕ) : ¬ IsStringAttractor [0, 1, 0] {x} := by
  intro h
  have := (card_le_card_of_isStringAttractor [0, 1, 0] (by decide) {x} h).2
  simp at this

example (T : List ℕ) (hT : 1 ≤ T.length) : ¬ IsStringAttractor T ∅ := by
  intro h
  have := (card_le_card_of_isStringAttractor T hT ∅ h).1
  simp at this

end CSLibExtTest.ComputerScience.StringAttractors
