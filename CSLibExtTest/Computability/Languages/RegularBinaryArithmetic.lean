/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.RegularBinaryArithmetic

/-! # Tests for fixed-width affine binary images -/

namespace Cslib.Language

-- Zero width discards even a nonzero initial carry.
example (a b : ℕ) : affineBits a b [] = [] := rfl

-- Leading zeros, a carry across three positions, and overflow at the left edge.
example : affineBits 1 1 [false, false, true, false] = [false, false, true, true] := by decide
example : affineBits 1 1 [false, true, true, true] = [true, false, false, false] := by decide
example : affineBits 1 1 [true, true, true, true] = [false, false, false, false] := by decide

-- Distinct words with the same doubled output; forward image must retain that output.
example : affineBits 2 0 ''
    ({[false, true, true, true], [true, true, true, true]} : Set (List Bool)) =
      {[true, true, true, false]} := by
  rw [Set.image_insert_eq, Set.image_singleton]
  exact Set.insert_eq_of_mem rfl

-- Tripling retains the low nibble of 21 and 45, respectively, not the high nibble.
example : affineBits 3 0 [false, true, true, true] = [false, true, false, true] := by decide
example : affineBits 3 0 [true, true, true, true] = [true, true, false, true] := by decide

-- Neither coefficient has to be positive, and the initial carry can exceed the multiplier.
example : affineBits 0 17 [true, false, true] = [false, false, true] := by decide
example : affineBits 4 7 [false, false, true, true] = [false, false, true, true] := by decide

-- The public statements talk about images of languages and the standard big-endian codec.
example {L : Language Bool} (h : L.IsRegular) (a b : ℕ) :
    Language.IsRegular
      ((fun w : List Bool => Nat.toBitsBE w.length (a * Nat.ofBitsBE w + b)) '' L) := by
  simpa only [← affineBits_eq_toBitsBE] using IsRegular.affineBits_image h a b

#print axioms affineBits_eq_toBitsBE
#print axioms ofBitsBE_affineBits
#print axioms IsRegular.affineBits_image
#print axioms IsRegular.incrementBits_image
#print axioms IsRegular.doubleBits_image
#print axioms IsRegular.tripleBits_image

end Cslib.Language
