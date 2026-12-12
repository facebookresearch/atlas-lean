/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Encoding.LengthFrame

/-! Bit-level checks for empty payloads, width boundaries and strict extensions. -/

namespace Cslib.Encoding

-- An empty payload still contributes one delimiter bit.
example : lengthFrame compactLengthHeader id ([] : List Bool) = [true] := by decide

-- Across this boundary the width grows from three to four, and the low field rolls over.
example : compactLengthHeader 14 = [false, false, true, false, false, true, true, true] := by
  decide

example : compactLengthHeader 15 =
    [false, false, true, false, true, false, false, false, false] := by decide

-- The identity payload map has comparable outputs, but its compact frames do not.
example : ¬ lengthFrame compactLengthHeader id [true] <+:
    lengthFrame compactLengthHeader id [true, false] :=
  (compact_lengthFrame (F := id) Function.injective_id).1 (by decide)

-- Prefix separation also certifies that arbitrary source objects remain distinguishable.
example {α : Type*} (F : α → List Bool) (hF : Function.Injective F) :
    Function.Injective (lengthFrame compactLengthHeader F) :=
  (compact_lengthFrame hF).1.injective

-- At 255 payload bits the direct header costs 17 bits; the iterated header costs 15.
example (p : List Bool) (h : p.length = 255) :
    (lengthFrame ExpGolomb.encodeUnsigned id p).length = 272 ∧
      (lengthFrame compactLengthHeader id p).length = 270 := by
  constructor
  · rw [(expGolomb_lengthFrame (F := id) Function.injective_id).2 p]
    simp only [id_eq, h]
    decide
  · rw [(compact_lengthFrame (F := id) Function.injective_id).2 p]
    simp only [id_eq, h]
    decide

end Cslib.Encoding
