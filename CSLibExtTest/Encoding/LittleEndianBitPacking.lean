/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Encoding.LittleEndianBitPacking
import MathlibExt.Data.List.ToChunksUniform

/-! # Tests for little-endian bit packing -/

namespace LittleEndianBitPackingTests

open Cslib.Encoding.LittleEndianBitPacking
open Cslib.Crypto.MerkleDamgardPadding
  (encodeLength decodeLength length_encodeLength encodeLength_decodeLength decodeLength_lt
    decodeLength_encodeLength)

private theorem encodedChunks (os : List Nat) :
    (os.flatMap (encodeLength 8)).toChunks 8 = os.map (encodeLength 8) :=
  List.toChunks_flatMap_of_const_length (by decide) _ _ (fun o _ => length_encodeLength 8 o)

-- The public chunking law reduces each vector to a kernel computation on the padded bits.
private theorem packBits_eq (b : List Bool) (os : List Nat)
    (hbits : b ++ List.replicate (octetFill b.length) false = os.flatMap (encodeLength 8))
    (hfit : os.all (fun o => decide (o < 256)) = true) : packBits b = os := by
  rw [packBits.eq_def, hbits, encodedChunks, List.map_map]
  conv_rhs => rw [← List.map_id os]
  apply List.map_congr_left
  intro o ho
  exact (decodeLength_encodeLength 8 o).trans
    (Nat.mod_eq_of_lt (of_decide_eq_true ((List.all_eq_true.mp hfit) o ho)))

example : octetFill 0 = 0 ∧ octetFill 8 = 0 ∧ octetFill 9 = 7 ∧ octetFill 15 = 1 := by decide

example : packBits [] = [] := packBits_eq _ _ (by decide) (by decide)

example : packBits [true, false] = [1] := packBits_eq _ _ (by decide) (by decide)

example : packBits (List.replicate 8 true) = [255] := packBits_eq _ _ (by decide) (by decide)

example : packBits [true, false, false, false, false, false, false, true, true] = [129, 1] :=
  packBits_eq _ _ (by decide) (by decide)

example : packBits [true] = packBits [true, false] := by
  rw [packBits_eq [true] [1] (by decide) (by decide), packBits_eq [true, false] [1] (by decide) (by decide)]

example : encodeLength 3 (decodeLength [true, false, true]) = [true, false, true] :=
  encodeLength_decodeLength [true, false, true]

example : decodeLength [true, true, true] < 8 := decodeLength_lt [true, true, true]

example : decodeLength (encodeLength 8 255) = 255 := by
  rw [decodeLength_encodeLength]
  decide

-- At the first out-of-range value, truncation invalidates the lossless round trip.
example : decodeLength (encodeLength 8 256) ≠ 256 := by decide

example : (encodeLength 8 1).length = 8 := by
  apply length_mem_packBits_chunks [true]
  have hbits : [true] ++ List.replicate (octetFill [true].length) false =
      [1].flatMap (encodeLength 8) := by decide
  rw [hbits]
  rw [encodedChunks]
  exact List.mem_cons_self

example : (packBits (List.replicate 9 true)).length = 2 := by
  rw [length_packBits]
  decide

example : 255 < 256 := packBits_lt (List.replicate 8 true) 255 (by
  rw [packBits_eq _ [255] (by decide) (by decide)]
  decide)

example :
    (packBits [false, true]).flatMap (encodeLength 8) =
      [false, true, false, false, false, false, false, false] := by
  rw [flatMap_packBits]
  decide

example :
    List.toChunks 8 (([128, 1] : List (Fin 256)).flatMap (fun o => encodeLength 8 o.val) ++
        [255].flatMap (encodeLength 8)) =
      [encodeLength 8 128, encodeLength 8 1, encodeLength 8 255] := by
  rw [toChunks_octets_append _ _ (by decide), encodedChunks]
  rfl

end LittleEndianBitPackingTests
