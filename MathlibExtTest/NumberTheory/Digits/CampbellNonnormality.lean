/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CampbellNonnormality
import Mathlib.Analysis.Real.OfDigits

open MetaMathlibExt

example : ¬ NormalNumber.IsNormalInBase 10 campbellConstant :=
  not_isNormalInBase_campbellConstant

-- The zero block is not empty; the first nonzero block is most significant digit first.
example : campbellBlock 9 = [0] ∧ campbellBlock 10 = [1, 0] ∧
    campbellConcatDigit 9 = 1 ∧ campbellConcatDigit 10 = 0 := by decide +kernel

-- Decimal length changes at this boundary, but the suffix still has at least two zeros.
example : campbellBlock 99 = [9, 0, 0] ∧ campbellBlock 100 = [1, 0, 0, 0] ∧
    campbellBlock 101 = [1, 1, 0, 0] := by decide +kernel

-- A finite check on the first complete two-digit decade, including its nine leading zero blocks.
example : let ds := (List.range 99).flatMap fun i => campbellBlock (i + 1)
    ds.length = 270 ∧ ds.count 0 = 108 := by decide +kernel

-- Without a digit below nine in the tail, floor digits need not recover the input stream.
example : NormalNumber.digitSeq 10 (Real.ofDigits (fun _ => Fin.last 9)) 0 ≠ 9 := by
  rw [Real.ofDigits_const_last_eq_one]
  norm_num [NormalNumber.digitSeq, Int.fract]
