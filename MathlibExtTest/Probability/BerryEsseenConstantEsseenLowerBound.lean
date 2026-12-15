/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseenConstantEsseenLowerBound
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open BerryEsseenConstant BerryEsseenWanted

namespace MathlibExtTest.BerryEsseenConstantEsseenLowerBound

-- The statement that moved with the theorem is the inequality between the two constants.
example : esseen1956LowerBound ↔ esseenConstant ≤ value := Iff.rfl

example : esseenConstant ≤ value := esseen1956LowerBound_holds

-- Esseen's constant exceeds `2/5`, since `√10 > 3.16` and `√(2π) < 2.51`.
private theorem twoFifths_lt_esseenConstant : (2 / 5 : ℝ) < esseenConstant := by
  have h10 : (3.16 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2pi : Real.sqrt (2 * Real.pi) < 2.51 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  unfold esseenConstant
  rw [lt_div_iff₀ (by positivity)]
  linarith

-- Hence the coefficient `2/5` is not admissible: some standardized law and sample size violate
-- the Berry–Esseen bound with that coefficient.
example : ¬ IsAdmissible (2 / 5) := fun h =>
  (twoFifths_lt_esseenConstant.trans_le
    (esseen1956LowerBound_holds.trans (value_le_of_isAdmissible h))).false

-- With the admissible coefficient `42`, the optimal constant lies between Esseen's constant
-- and `42`.
example : esseenConstant ≤ value ∧ value ≤ 42 :=
  ⟨esseen1956LowerBound_holds, value_le_fortyTwo⟩

end MathlibExtTest.BerryEsseenConstantEsseenLowerBound
