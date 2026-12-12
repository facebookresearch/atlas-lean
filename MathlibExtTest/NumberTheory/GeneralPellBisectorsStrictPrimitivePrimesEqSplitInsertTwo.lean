/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralPellBisectorsStrictPrimitivePrimesEqSplitInsertTwo
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.GeneralPellBisectorsExistsStrictlyPrimitiveDvdIffSplit

/-!
# Tests for strictly primitive primes and splitting

At `d = 5`, these tests apply the set equality to the exceptional prime `2`, the odd split
prime `11`, the nonsplit prime `3`, and the composite `4`. The number field, square root,
and outside unit are retained as hypotheses in corollaries of the theorem.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(b).
-/

namespace MathlibExtTest.NumberTheory.GeneralPellBisectorsStrictPrimitivePrimesEqSplitInsertTwo

open MetaMathlibExt

private theorem five_squarefree : Squarefree (5 : ℤ) :=
  (by norm_num : Prime (5 : ℤ)).squarefree

example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    2 ∈ strictPrimitivePrimes 5 := by
  rw [strictPrimitivePrimes_eq_split_insert_two 5 (by norm_num) five_squarefree K hK s
    (by simpa using hs) (by norm_num) hη]
  simp

example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    ((Ideal.span {(11 : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
  have h11 : 11 ∈ strictPrimitivePrimes 5 := by
    refine ⟨by norm_num, 1, by norm_num, 4, 1, ?_, ?_⟩
    · norm_num [Int.isCoprime_iff_gcd_eq_one]
    · norm_num
  rw [strictPrimitivePrimes_eq_split_insert_two 5 (by norm_num) five_squarefree K hK s
    (by simpa using hs) (by norm_num) hη] at h11
  exact ((Set.mem_insert_iff.mp h11).resolve_left (by norm_num)).2

example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s})
    (h11 : ((Ideal.span {(11 : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    11 ∈ strictPrimitivePrimes 5 := by
  rw [strictPrimitivePrimes_eq_split_insert_two 5 (by norm_num) five_squarefree K hK s
    (by simpa using hs) (by norm_num) hη]
  norm_num [h11]

example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    3 ∉ strictPrimitivePrimes 5 := by
  have h3 : ((Ideal.span {(3 : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard ≠ 2 := by
    intro hsplit
    obtain ⟨x, y, hcop, hdiv⟩ :=
      (exists_strictlyPrimitive_dvd_iff_split 5 (by norm_num) five_squarefree K hK s
        (by simpa using hs) 3 (by norm_num) (by norm_num)).mpr hsplit
    have hmod : (x : ZMod 3) ^ 2 - 5 * (y : ZMod 3) ^ 2 = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - 5 * y ^ 2) 3).mpr hdiv
      simpa using h
    have hfinite : ∀ a b : ZMod 3, a ^ 2 - 5 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
    obtain ⟨hx, hy⟩ := hfinite _ _ hmod
    have hdx : (3 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx
    have hdy : (3 : ℤ) ∣ 5 * y :=
      ((ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy).mul_left 5
    exact (by norm_num : Prime (3 : ℤ)).not_isUnit (hcop.isUnit_of_dvd' hdx hdy)
  rw [strictPrimitivePrimes_eq_split_insert_two 5 (by norm_num) five_squarefree K hK s
    (by simpa using hs) (by norm_num) hη]
  norm_num [h3]

example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    4 ∉ strictPrimitivePrimes 5 := by
  rw [strictPrimitivePrimes_eq_split_insert_two 5 (by norm_num) five_squarefree K hK s
    (by simpa using hs) (by norm_num) hη]
  norm_num

end MathlibExtTest.NumberTheory.GeneralPellBisectorsStrictPrimitivePrimesEqSplitInsertTwo
