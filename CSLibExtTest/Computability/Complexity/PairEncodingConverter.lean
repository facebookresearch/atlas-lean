/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for the canonical code of lists

The code of a list splits at its head (`bitEncode_cons`) and is the concatenation of the
self-delimiting codes of its elements (`bitEncode_eq_flatMap`), for an encoded type in any
universe; both are checked against the value of the code on `[1, 2]` and on the empty list. The
code of a list of bits has three bits per bit (`length_bitEncode_list`), on four bits and on the
empty list.
-/

namespace CSLibExtTest.Computability.Complexity.PairEncodingConverter

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.DenseSAT.Converter

universe u

/-- Both list lemmas apply to an encoded type in any universe. -/
example {α : Type u} [MetaMathlibExt.BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l ∧
      bitEncode (a :: l) = (a :: l).flatMap fun b => delimit (bitEncode b) :=
  ⟨bitEncode_cons a l, bitEncode_eq_flatMap (a :: l)⟩

/-- The code of `[1, 2]` splits at its head. -/
example : bitEncode ([1, 2] : List ℕ) = delimit (bitEncode (1 : ℕ)) ++ bitEncode ([2] : List ℕ) :=
  bitEncode_cons 1 [2]

/-- The code of a list of bit lists splits at its head too. -/
example : bitEncode ([[true], []] : List (List Bool)) =
    delimit (bitEncode [true]) ++ bitEncode ([[]] : List (List Bool)) :=
  bitEncode_cons [true] [[]]

/-- The code of `[1, 2]`, element by element: `1` is the bit `1` and `2` the bits `0, 1`, least
significant bit first, and each is written in self-delimiting form. -/
example : bitEncode ([1, 2] : List ℕ) = [true, true, false, true, false, true, true, false] := by
  rw [bitEncode_eq_flatMap]
  decide

/-- The empty list has the empty code. -/
example : bitEncode ([] : List ℕ) = [] := by
  rw [bitEncode_eq_flatMap]
  rfl

/-- Four bits have a code of twelve bits. -/
example : (bitEncode [true, false, false, true]).length = 12 := by
  rw [length_bitEncode_list]
  rfl

/-- The empty list of bits has a code of length zero. -/
example : (bitEncode ([] : List Bool)).length = 0 := by
  rw [length_bitEncode_list]
  rfl

end CSLibExtTest.Computability.Complexity.PairEncodingConverter
