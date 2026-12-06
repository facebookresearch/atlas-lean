/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile
import Mathlib.Tactic.NormNum

open Asymptotics Filter MetaMathlibExt

-- The constant profile has exactly one place in each block, starting at index one.
example : seqHeightIndex (fun _ => 1) 0 = 0 := seqHeightIndex_const_one 0

example :
    (fun i : ℕ => (seqHeightIndex (fun _ => 1) i : ℝ)) ~[atTop]
      fun i : ℕ => ((i : ℝ) / 1) ^ (1 / (1 : ℝ)) := by
  simp only [seqHeightIndex_const_one, div_one, Real.rpow_one]
  exact IsEquivalent.refl

-- Compute the height at the prime 3 and the second block index separately.
example : canonicalSeqHeight (fun _ => 1) 3 = 2 ∧ seqHeightIndex (fun _ => 1) 2 = 2 := by
  refine ⟨?_, seqHeightIndex_const_one 2⟩
  rw [canonicalSeqHeight_apply_prime _ Nat.prime_three, seqHeightIndex_const_one]
  decide

example : canonicalSeqHeight (fun _ => 1) 2 = 1 ∧ seqHeightIndex (fun _ => 1) 1 = 1 := by
  refine ⟨?_, seqHeightIndex_const_one 1⟩
  rw [canonicalSeqHeight_apply_prime _ Nat.prime_two, seqHeightIndex_const_one]
  decide

example :
    (fun i : ℕ => (seqHeightIndex (fun _ => 1) i : ℝ)) ~[atTop] fun i : ℕ => (i : ℝ) := by
  let c : ℝ := profilePartialSum (fun _ => 1) 0
  have h (k : ℕ) : profilePartialSum (fun _ => 1) k = k + profilePartialSum (fun _ => 1) 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [profilePartialSum_succ, ih]; omega
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnorm : Tendsto (fun k : ℕ => ‖(k : ℝ)‖) atTop atTop :=
    hnat.congr fun k => (Real.norm_of_nonneg (Nat.cast_nonneg k)).symm
  have hadd : (fun k : ℕ => (k : ℝ) + c) ~[atTop] fun k => (k : ℝ) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop hnorm
  have hcum : (fun k : ℕ => (profilePartialSum (fun _ => 1) k : ℝ)) ~[atTop]
      fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ (1 : ℝ) := by
    simp only [Real.rpow_one, one_mul]
    exact hadd.congr_left (Eventually.of_forall fun k => by
      dsimp only [c]
      rw [h k, Nat.cast_add])
  simpa only [div_one, Real.rpow_one] using (seqHeightIndex_isEquivalent one_pos one_pos hcum).1
