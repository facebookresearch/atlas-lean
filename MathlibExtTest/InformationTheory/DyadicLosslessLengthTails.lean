/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DyadicLosslessLengthTails
import Mathlib.Tactic.NormNum

open InformationTheory Finset
open scoped ENNReal

-- Four equally likely symbols: only three binary strings have length at most one.
-- Any injective compressor must spend at least two bits with probability at least 1/4.
example (c : ℕ → ℕ) (hc : Function.Injective c) :
    (4:ℝ≥0∞)⁻¹ ≤ ∑' i, if 1 < Nat.log 2 (c i+1) then
      (if i < 4 then (4:ℝ≥0∞)⁻¹ else 0) else 0 := by
  let p := fun i : ℕ => if i<4 then (4:ℝ≥0∞)⁻¹ else 0
  have mono : Antitone p := by
    intro i j h;dsimp only [p];split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have pn : ∑' i,p i=1 := by
    rw [tsum_eq_sum (s := range 4) (fun i hi => by simp [p, show ¬i<4 by simpa using hi])]
    have e : (∑ i ∈ range 4,p i) = ∑ _i ∈ range 4,(4:ℝ≥0∞)⁻¹ :=
      sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    rw [e,sum_const,card_range,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h := (dyadic_lossless_length_tails p mono pn).1 c hc 1
  have z : (∑' i : ℕ, if 2^(1+1) ≤ i+1 then p i else 0) = (4:ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single 3]
    · norm_num [p]
    · intro j hj
      change (if 4 ≤ j+1 then (if j<4 then _ else 0) else 0) = 0
      split_ifs <;> first | rfl | omega
  change (∑' i : ℕ, if 2^(1+1) ≤ i+1 then p i else 0) ≤ _ at h
  rw [z] at h;exact h
