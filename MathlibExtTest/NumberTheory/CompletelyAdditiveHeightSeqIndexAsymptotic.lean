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

-- The first three prime heights are 1, 2 and 3, and the cutoff includes 5 itself.
example :
    (∑ p ∈ (Finset.Iic ⌊(↑(5 : ℕ) : ℝ)⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 1) p : ℝ) / p) = 53 / 30 := by
  rw [Nat.floor_natCast]
  have hs : (Finset.Iic 5).filter Nat.Prime = {2, 3, 5} := by decide
  have h₂ : canonicalSeqHeight (fun _ => 1) 2 = 1 := by
    rw [canonicalSeqHeight_apply_prime _ Nat.prime_two, seqHeightIndex_const_one]
    decide
  have h₃ : canonicalSeqHeight (fun _ => 1) 3 = 2 := by
    rw [canonicalSeqHeight_apply_prime _ Nat.prime_three, seqHeightIndex_const_one]
    decide
  have h₅ : canonicalSeqHeight (fun _ => 1) 5 = 3 := by
    rw [canonicalSeqHeight_apply_prime _ Nat.prime_five, seqHeightIndex_const_one]
    decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h₂, h₃, h₅]
  norm_num

-- Independently recover the real-cutoff order of growth for the partition profile.
example :
    (fun x : ℝ => ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 1) p : ℝ) / p) =Θ[atTop]
      (fun x : ℝ => x ^ (1 / (1 : ℝ)) / Real.log x ^ (1 + 1 / (1 : ℝ))) := by
  norm_num [Real.rpow_one, Real.rpow_two] at *
  exact canonicalSeq_partitionProfile_growth.1

example (hcum : (fun k : ℕ => (profilePartialSum (fun _ => 1) k : ℝ)) ~[atTop]
    (fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ (1 : ℝ))) :
    (fun x : ℝ => ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 1) p : ℝ) / p) ~[atTop]
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log (Nat.primeCounting ⌊x⌋₊)) := by
  simpa only [div_one, Real.rpow_one, one_mul] using
    (canonicalSeq_primeHarmonicSum one_pos one_pos hcum).1
