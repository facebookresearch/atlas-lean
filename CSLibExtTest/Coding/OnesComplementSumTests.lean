/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.OnesComplementSum

namespace Cslib.CodingTheory.OnesComplement

/-! ## Normalization, carry, and the two zeros -/

example : normalize 0 = 0 ∧ normalize 65535 = 65535 ∧ normalize 131070 = 65535 := by decide
example : normalize 65536 < 65536 := normalize_lt _
example : normalize 0 = 0 ↔ (0 : Nat) = 0 := normalize_eq_zero_iff _
example : normalize 131070 % 65535 = 131070 % 65535 := normalize_mod _
example : normalize 65535 = 65535 := normalize_of_le _ (by decide)
example : normalize (normalize 65536 + 65534) = normalize (65536 + 65534) :=
  normalize_normalize_add _ _
example : normalize 65536 < 65536 ∧ normalize 65536 % 65535 = 65536 % 65535 ∧
    ((65536 = 0 ∧ normalize 65536 = 0) ∨ (65536 ≠ 0 ∧ 1 ≤ normalize 65536)) :=
  normalize_spec _
example : normalize 65536 = 1 := (normalize_eq_iff _ _).2 (Or.inr (by decide))
example : normalize 131070 = 65535 := normalize_eq_of_ne_zero _ _ (by decide) (by decide)
  (by decide) (by decide)
example : normalize 65535 = normalize 131070 := (normalize_eq_normalize_iff _ _).2 (by decide)
example : normalize 0 ≠ normalize 65535 := by decide
example : add 65535 1 = 1 ∧ add 0 65535 = 65535 := by decide
example : add 65535 65535 = normalize (65535 + 65535) := add_eq_normalize _ _ (by decide) (by decide)
example : add 131071 0 ≠ normalize (131071 + 0) := by decide
example : [65535, 1].foldl add (normalize 65538) = normalize (65538 + [65535, 1].sum) :=
  foldl_add _ (by simp [Words16]) _

/-! ## Deferred carries, grouping, and byte order -/

-- RFC 1071, section 3.
example : sum [0x0001, 0xF203, 0xF4F5, 0xF6F7] = 0xDDF2 := by decide
example : foldCarry 0x2DDF0 = 0xDDF2 := by decide
example : complement 0xDDF2 = 0x220D := by decide
example : checksum [0x0001, 0xF203, 0xF4F5, 0xF6F7] = 0x220D := by decide

example : sum [65535, 1] = normalize [65535, 1].sum := sum_eq_normalize _ (by simp [Words16])
example : sum [65535, 65535] < 65536 := sum_lt _ (by simp [Words16])
example : sum [1, 65535] = sum [65535, 1] := sum_perm (by simp [Words16]) (List.Perm.swap ..)
example : sum ([65535] ++ [1, 0]) = add (sum [65535]) (sum [1, 0]) :=
  sum_append _ _ (by simp [Words16]) (by simp [Words16])
example : sum ([65535] ++ (255 * 256 + 255) :: [2]) =
    add (sum ([65535] ++ [255 * 256])) (sum (255 :: [2])) :=
  sum_split_word _ _ _ _ (by simp [Words16]) (by simp [Words16]) (by decide) (by decide)

example : swapBytes 0x12AB = 0xAB12 := by decide
example : swapBytes 65535 < 65536 := swapBytes_lt _ (by decide)
example : swapBytes (swapBytes 0x12AB) = 0x12AB := swapBytes_swapBytes _ (by decide)
example : swapBytes (add 65534 2) = add (swapBytes 65534) (swapBytes 2) :=
  add_swapBytes _ _ (by decide) (by decide)
example : sum ([65534, 2].map swapBytes) = swapBytes (sum [65534, 2]) :=
  sum_swapBytes _ (by simp [Words16])

/-! ## Receiver check and incremental updates -/

example : checksum [] < 65536 := checksum_lt _
example : verifies [] = false ∧ verifies [0] = false ∧ verifies [65535] = true := by decide
example : verifies [65535, 65535] = true := (verifies_iff _ (by simp [Words16])).2 (by decide)
example : verifies (checksum [0] :: [0]) = true := verifies_checksum _ (by simp [Words16])
example : verifies (0 :: [65535]) = true :=
  (verifies_field_iff _ (by simp [Words16]) 0 (by decide)).2 (by decide)
example : ¬ (verifies [0, 0] = true ↔ ([0, 0] : List Nat).sum % 65535 = 0) := by decide

-- RFC 1624, sections 4 and 5. Both zero bit patterns verify for these data.
example : updateChecksum 0xDD2F 0x5555 0x3285 = 0 := by decide
example : updateChecksumLegacy 0xDD2F 0x5555 0x3285 = 65535 := by decide
example : verifies [0, 0xCD7A, 0x3285] = true ∧ verifies [65535, 0xCD7A, 0x3285] = true := by decide
example : updateChecksum (checksum ([0xCD7A] ++ 0x5555 :: [])) 0x5555 0x3285 =
    checksum ([0xCD7A] ++ 0x3285 :: []) :=
  updateChecksum_eq_checksum _ _ _ _ (by simp [Words16]) (by decide) (by decide)
example : updateChecksum (checksum [1]) 1 0 = 0 ∧ checksum [0] = 65535 :=
  updateChecksum_all_zero [] [] _ _ (by simp [Words16]) (by decide) (by decide)
example : updateChecksum (checksum [1]) 1 0 ≠ checksum [0] := by decide

example : updateChecksumLegacy (checksum [1]) 1 2 = checksum [2] :=
  (updateChecksumLegacy_vs_checksum [] [] _ _ (by simp [Words16]) (by decide)).1 (by decide)
example : updateChecksumLegacy (checksum ([0xCD7A] ++ 0x5555 :: [])) 0x5555 0x3285 = 65535 :=
  (updateChecksumLegacy_vs_checksum [0xCD7A] [] _ _ (by simp [Words16]) (by decide)).2
    (by decide) (by decide)
example : checksum [65535, 65535] = 0 ∧ checksum [65535, 0] = 0 ∧
    updateChecksumLegacy (checksum [65535, 0]) 0 65535 = 0 := by decide

end Cslib.CodingTheory.OnesComplement
