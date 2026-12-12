/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.LogarithmicParameterIntegral

open Set Real LogarithmicParameterIntegral

-- The integral representative extends continuously even when both coordinates tend to zero.
example : ContinuousWithinAt (fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..z.2, z.1 ^ s)
    (Icc (0 : ℝ) 1 ×ˢ Ici 0) (0, 0) := continuous_extension.1 _ (by simp)

-- Lebl's one-variable slice has values zero and one on its opposite edges.
example : (∫ s in (0 : ℝ)..1, (0 : ℝ) ^ s) = 0 ∧ (∫ s in (0 : ℝ)..1, (1 : ℝ) ^ s) = 1 :=
  continuous_extension.2.2 1 zero_le_one

-- An interior spatial point and a parameter beyond the unit square.
example : (∫ s in (0 : ℝ)..2, (1 / 2 : ℝ) ^ s) = ((1 / 2 : ℝ) ^ (2 : ℝ) - 1) / log (1 / 2) :=
  continuous_extension.2.1 _ (by norm_num) 2 (by norm_num)

-- The original integral of Example 9.1.3 is log 2.
example : (∫ x in (0 : ℝ)..1, (x - 1) / log x) = log 2 := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using integral_quotient 1 zero_le_one

-- Exponent three gives log 4, outside the square used in the textbook example.
example : (∫ x in (0 : ℝ)..1, (x ^ (3 : ℝ) - 1) / log x) = log 4 := by
  simpa [show (1 : ℝ) + 3 = 4 by norm_num] using integral_quotient 3 (by norm_num)
