/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TelescopingWordLaw
meta import MathlibExt.Complexity.TelescopingWordLaw

open ComplexityTheory.InputLengthLaw

-- Length-first order: 0, 1, 00, 01, 10, 11. In particular, 00 is not the first word.
#guard cumulative 0 0 = 1/4
#guard cumulative 0 1 = 1/2
#guard cumulative 1 0 = 13/24
#guard cumulative 1 3 = 2/3
#guard cumulative 2 7 = 3/4

-- Crossing the width boundary adds exactly one length-two word, not a length-one atom.
#guard cumulative 1 0 - cumulative 0 1 = 1/24

example : (law ⟨1,0⟩).toReal = 1/24 := by rw [atom]; norm_num

-- The tail beyond the two complete shells added above is still 1/3.
example : (∑' j : ℕ, ∑ v : Fin (2 ^ (j + 2 + 1)), (law ⟨j + 2,v⟩).toReal) = 1/3 := by
  rw [tail]; norm_num
