/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode

/-! Tests for polynomial-time decoding. -/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- `Unit` is encoded as the empty bit string.
example : bitEncode () = [] := rfl

example : bitDecode (α := Unit) [false] = none := rfl

-- The non-canonical binary string `[false]` decodes to `2`, and decoding with a default inverts
-- encoding.
example : decodeD (α := ℕ) [false] = 2 := by decide

example : decodeD (α := ℕ) (bitEncode 6) = 6 := decodeD_bitEncode 6

-- The types of a decoded quantified CNF formula have polynomial-time decoding.
example : PolyDecode (List (Bool × ℕ) × List (List (ℕ × Bool))) := inferInstance

example : PolyDecode (List Unit × List (List Bool)) := inferInstance

-- Pairing on a decodable type.
example : IsPolyTime fun l : List ℕ => (l, l) :=
  isPolyTime_fun_pair isPolyTime_fun_id isPolyTime_fun_id

-- Recognizing a well-formed pair of a bit and a number.
example : IsPolyTime fun s : List Bool => (bitDecode (α := Bool × ℕ) s).isSome :=
  PolyDecode.isPolyTime_isSome
