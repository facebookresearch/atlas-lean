/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ReverseComplementCompleteSequences
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for optimal reverse-complement-complete DNA sequences

Concrete checks over the DNA bases `A, C, G, T`, encoded as `0, 1, 2, 3 : Fin 4` with the
complement `dnaComplement`: reverse complements and palindromes of DNA words, RC complete DNA
sequences of orders `1` and `2` with positive and negative examples, and `optimalLength`
evaluated directly and through the main theorems.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ReverseComplementCompleteSequences

open Domains.Biology.ComputationalBiology.ReverseComplementCompleteSequences
open MetaMathlibExt.ReverseComplement InfiniteWord
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (dnaComplement)

/-! ### Reverse complements of DNA words -/

-- `TTCG` has reverse complement `CGAA`.
example : rc dnaComplement ![3, 3, 1, 2] = ![1, 2, 0, 0] := by decide

-- `ACGT` is its own reverse complement, `AAGT` is not.
example : rc dnaComplement ![0, 1, 2, 3] = ![0, 1, 2, 3] := by decide

example : rc dnaComplement ![0, 0, 2, 3] ≠ ![0, 0, 2, 3] := by decide

/-! ### RC complete DNA sequences -/

/-- **Test DNA sequence `AACAGCCGATA`.** The DNA sequence `AACAGCCGATA`, encoded as
`0, 0, 1, 0, 2, 1, 1, 2, 0, 3, 0`, read with `10` windows of length `2`; positions from `11` on
hold `A`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (definition of
an RC complete sequence). -/
def s10 : ℕ → Fin 4 := fun n => ([0, 0, 1, 0, 2, 1, 1, 2, 0, 3, 0] : List (Fin 4)).getD n 0

example : IsRCComplete dnaComplement 2 10 s10 := by
  unfold IsRCComplete
  decide

example : ¬ IsRCComplete dnaComplement 2 9 s10 := by
  unfold IsRCComplete
  decide

example : IsRCComplete dnaComplement 1 2 fun n => if n = 0 then (0 : Fin 4) else 1 := by
  unfold IsRCComplete
  decide

example : ¬ IsRCComplete dnaComplement 1 2 fun _ => (0 : Fin 4) := by
  unfold IsRCComplete
  decide

/-! ### `optimalLength` -/

example : optimalLength 1 ≤ 2 :=
  Nat.sInf_le ⟨fun n => if n = 0 then (0 : Fin 4) else 1, by unfold IsRCComplete; decide⟩

example : optimalLength 1 ≠ 0 := by
  rw [optimalLength, minLength, Ne, Nat.sInf_eq_zero]
  rintro (⟨u, hu⟩ | he)
  · obtain ⟨i, hi, -⟩ := hu ![0]
    exact Nat.not_lt_zero i hi
  · exact (Set.eq_empty_iff_forall_notMem.1 he) 2
      ⟨fun n => if n = 0 then (0 : Fin 4) else 1, by unfold IsRCComplete; decide⟩

example : optimalLength 2 ≤ 10 := Nat.sInf_le ⟨s10, by unfold IsRCComplete; decide⟩

example : optimalLength 1 = 2 := by
  have := two_mul_optimalLength_odd 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one] at this
  omega

example : optimalLength 3 = 32 := by
  have := two_mul_optimalLength_odd 1
  simp only [Nat.mul_one, Nat.reduceAdd, Nat.reducePow] at this
  omega

example : optimalLength 2 = 10 := optimalLength_two

example : optimalLength 2 ≠ 11 := by
  rw [optimalLength_two]
  decide

example : 136 < optimalLength 4 := by
  have := four_pow_add_lt_two_mul_optimalLength_even (m := 2) le_rfl
  simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceAdd] at this
  omega

/-! ### Lower bounds and palindrome counts -/

example : Nat.card {x : Fin 2 → Fin 4 // rc dnaComplement x = x} = 4 :=
  natCard_palindromes_even 1

example : (palindromes dnaComplement 2).card = 4 := by decide

example : (palindromes dnaComplement 3).card = 0 := by decide

example : 4 ^ 2 + 4 ≤ 2 * 10 := by
  have := four_pow_add_le_two_mul (k := 2) (t := 10) (u := s10) (by unfold IsRCComplete; decide)
  rwa [natCard_palindromes_even 1] at this

example : 4 ^ 3 ≤ 2 * optimalLength 3 := four_pow_le_two_mul_optimalLength_odd 1

example : 4 ^ 4 + 4 ^ 2 ≤ 2 * optimalLength 4 := four_pow_add_le_two_mul_optimalLength_even 2

example : ¬ (2 * 10 = 4 ^ 2) := fun h =>
  absurd ((two_mul_eq_four_pow_iff (u := s10) (by unfold IsRCComplete; decide)).1 h).1
    (by decide)

example : 2 * 2 = 4 ^ 1 :=
  (two_mul_eq_four_pow_iff (u := fun n => if n = 0 then (0 : Fin 4) else 1)
    (by unfold IsRCComplete; decide)).2 (by decide)

end DomainsTest.Biology.ComputationalBiology.ReverseComplementCompleteSequences
