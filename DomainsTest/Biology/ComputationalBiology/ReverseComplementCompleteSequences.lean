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

Concrete checks over the DNA bases: reverse complements and palindromes of DNA words, RC complete
DNA sequences of orders `1` and `2` with positive and negative examples, and `optimalLength`
evaluated directly and through the main theorems.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ReverseComplementCompleteSequences

open Domains.Biology.ComputationalBiology.ReverseComplementCompleteSequences
open MetaMathlibExt.ReverseComplement InfiniteWord
open Domains.Biology.ComputationalBiology.ArrayDNASynthesis (Base)

private instance : Fintype Base := ⟨{.A, .C, .G, .T}, fun b => by cases b <;> simp⟩

/-! ### Reverse complements of DNA words -/

example : rc Base.complement ![.T, .T, .C, .G] = ![.C, .G, .A, .A] := by decide

example : rc Base.complement ![.A, .C, .G, .T] = ![.A, .C, .G, .T] := by decide

example : rc Base.complement ![.A, .A, .G, .T] ≠ ![.A, .A, .G, .T] := by decide

/-! ### RC complete DNA sequences -/

/-- **Test DNA sequence `AACAGCCGATA`.** The DNA sequence `AACAGCCGATA`, read with `10` windows
of length `2`; positions from `11` on hold `A`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (definition of
an RC complete sequence). -/
def s10 : ℕ → Base := fun n => [Base.A, .A, .C, .A, .G, .C, .C, .G, .A, .T, .A].getD n .A

example : IsRCComplete Base.complement 2 10 s10 := by
  unfold IsRCComplete
  decide

example : ¬ IsRCComplete Base.complement 2 9 s10 := by
  unfold IsRCComplete
  decide

example : IsRCComplete Base.complement 1 2 fun n => if n = 0 then Base.A else .C := by
  unfold IsRCComplete
  decide

example : ¬ IsRCComplete Base.complement 1 2 fun _ => Base.A := by
  unfold IsRCComplete
  decide

/-! ### `optimalLength` -/

example : optimalLength 1 ≤ 2 :=
  Nat.sInf_le ⟨fun n => if n = 0 then Base.A else .C, by unfold IsRCComplete; decide⟩

example : optimalLength 1 ≠ 0 := by
  rw [optimalLength, minLength, Ne, Nat.sInf_eq_zero]
  rintro (⟨u, hu⟩ | he)
  · obtain ⟨i, hi, -⟩ := hu ![.A]
    exact Nat.not_lt_zero i hi
  · exact (Set.eq_empty_iff_forall_notMem.1 he) 2
      ⟨fun n => if n = 0 then Base.A else .C, by unfold IsRCComplete; decide⟩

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

example : Nat.card {x : Fin 2 → Base // rc Base.complement x = x} = 4 :=
  natCard_palindromes_even 1

example : Nat.card {x : Fin 3 → Base // rc Base.complement x = x} = 0 :=
  natCard_palindromes_odd 1

example : 4 ^ 2 + 4 ≤ 2 * 10 := by
  have := four_pow_add_le_two_mul (k := 2) (t := 10) (u := s10) (by unfold IsRCComplete; decide)
  rwa [natCard_palindromes_even 1] at this

example : 4 ^ 3 ≤ 2 * optimalLength 3 := four_pow_le_two_mul_optimalLength_odd 1

example : 4 ^ 4 + 4 ^ 2 ≤ 2 * optimalLength 4 := four_pow_add_le_two_mul_optimalLength_even 2

example : ¬ (2 * 10 = 4 ^ 2) := fun h =>
  absurd ((two_mul_eq_four_pow_iff (u := s10) (by unfold IsRCComplete; decide)).1 h).1
    (by decide)

example : 2 * 2 = 4 ^ 1 :=
  (two_mul_eq_four_pow_iff (u := fun n => if n = 0 then Base.A else .C)
    (by unfold IsRCComplete; decide)).2 (by decide)

end DomainsTest.Biology.ComputationalBiology.ReverseComplementCompleteSequences
