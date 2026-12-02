/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.UlamWordsIsUlamWordZeros10101ZerosIff

namespace MathlibExtTest.Combinatorics.Words.UlamWordsIsUlamWordZeros10101ZerosIff

open MetaMathlibExt

example : IsUlamWord (List.replicate 2 false ++ [true, false, true, false, true] ++
    List.replicate 0 false) :=
  (isUlamWord_zeros_10101_zeros_iff 2 0 (by decide)).2 (by decide)

example : IsUlamWord (List.replicate 0 false ++ [true, false, true, false, true] ++
    List.replicate 2 false) :=
  (isUlamWord_zeros_10101_zeros_iff 0 2 (by decide)).2 (by decide)

example : ¬IsUlamWord (List.replicate 2 false ++ [true, false, true, false, true] ++
    List.replicate 2 false) := by
  intro h
  exact (by decide : ¬(Even 2 ∧ Even 2 ∧ (2 = 0 ∨ 2 = 0)))
    ((isUlamWord_zeros_10101_zeros_iff 2 2 (by decide)).1 h)

example : ¬IsUlamWord (List.replicate 3 false ++ [true, false, true, false, true] ++
    List.replicate 0 false) := by
  intro h
  exact (by decide : ¬(Even 3 ∧ Even 0 ∧ (3 = 0 ∨ 0 = 0)))
    ((isUlamWord_zeros_10101_zeros_iff 3 0 (by decide)).1 h)

example : ¬IsUlamWord (List.replicate 2 false ++ [true, false, true, false, true] ++
    List.replicate 3 false) := by
  intro h
  exact (by decide : ¬(Even 2 ∧ Even 3 ∧ (2 = 0 ∨ 3 = 0)))
    ((isUlamWord_zeros_10101_zeros_iff 2 3 (by decide)).1 h)

end MathlibExtTest.Combinatorics.Words.UlamWordsIsUlamWordZeros10101ZerosIff
