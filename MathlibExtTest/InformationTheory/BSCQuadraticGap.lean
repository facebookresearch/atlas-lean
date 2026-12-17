/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.BSCQuadraticGap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Radius selection and threshold-decoding diagnostics -/

namespace MathlibExtTest.InformationTheory.BSCQuadraticGap

open MathlibExt.InformationTheory.BSCQuadraticGap Real

-- At crossover 1/4 the entropy slope is ln 3. For a capacity gap of 1/8 bit, the chosen
-- radius increment spends at most 1/16 bit on ball growth, leaving the other half for collisions.
example : let p : ℝ := 1 / 4
    let r := p + log 2 / (16 * log 3)
    p < r ∧ r < 1 / 2 ∧ binEntropy r ≤ binEntropy p + log 2 / 16 := by
  dsimp only
  have h2 : 0 < log 2 := log_pos one_lt_two
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have h23 : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have hd : log (1 - 1 / 4) - log (1 / 4) = log 3 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have hinc : 0 < log 2 / (16 * log 3) := by positivity
  have ht : log 2 / (16 * log 3) < 1 / 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  apply (tangent (p := (1 / 4 : ℝ)) (r := 1 / 4 + log 2 / (16 * log 3))
    (by norm_num) (by linarith) (by linarith)).trans_eq
  rw [hd]; field_simp; ring

-- The three-bit repetition table corrects one flip at every position of either input word.
-- A radius-zero test also checks that a tie between labels is a failure, not a hidden tie-break.
private def rep (m : Fin 2) (_ : Fin 3) := decide (m = 1)
example : ∀ m : Fin 2, ∀ z : Fin 3 → Bool, (Finset.univ.filter fun i ↦ z i = true).card ≤ 1 →
    decode rep 1 (received (rep m) z) = some m := by decide +kernel
example : decode (fun (_ : Fin 2) (_ : Fin 1) ↦ false) 0 ![false] = none := by decide +kernel

end MathlibExtTest.InformationTheory.BSCQuadraticGap
