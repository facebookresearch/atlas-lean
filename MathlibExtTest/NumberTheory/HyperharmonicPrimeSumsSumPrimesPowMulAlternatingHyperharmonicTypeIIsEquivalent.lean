/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIsEquivalent
import Mathlib.Tactic.NormNum

/-!
# Tests for prime-weighted type I alternating hyperharmonic sums

All fourteen asymptotics are specialized at `α = 2`, `m = 3`, `q = 3`, `y = 3`.
A further restricted harmonic instance uses `y = 1`, `m = 2`, giving logarithm
exponent `-1`.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 11 (`jis-2024-24.4.1-thm-11`).
-/

namespace MathlibExtTest.NumberTheory

namespace HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIsEquivalent

open Asymptotics Filter Finset MetaMathlibExt

private noncomputable abbrev HI (s : ℝ) (r : ℕ) : ℕ → ℝ :=
  fun n => signedIteratedPartialSum true (generalizedHarmonic s) r n

private noncomputable abbrev S (f : ℕ → ℝ) : ℕ → ℝ :=
  fun x => ∑ l ∈ Icc 1 x, (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 * f l ^ 3

private noncomputable abbrev T (f : ℕ → ℝ) : ℕ → ℝ :=
  fun x => ∑ l ∈ (Icc 1 x).filter (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
    (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 * f l ^ 3

private noncomputable abbrev Z : ℝ := ∑' i : ℕ, 1 / (i : ℝ) ^ 3

private theorem odd_harmonic_sum : S (HI 1 7) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 12 * Real.log x ^ 5 / 1327104 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem odd_harmonic_restricted_sum : T (HI 1 7) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 12 / (1327104 * Real.log x ^ 7) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem odd_zeta_sum : S (HI 3 7) ~[atTop]
    fun x : ℕ => Z ^ 3 * (x : ℝ) ^ 12 * Real.log x ^ 2 / 1327104 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem odd_zeta_restricted_sum : T (HI 3 7) ~[atTop]
    fun x : ℕ => Z ^ 3 * (x : ℝ) ^ 12 / (1327104 * Real.log x ^ 10) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem signed_harmonic_sum : S (fun l => (-1 : ℝ) ^ (l - 1) * HI 1 6 l) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 9 * Real.log x ^ 5 / 36864 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem signed_harmonic_restricted_sum : T (fun l => (-1 : ℝ) ^ (l - 1) * HI 1 6 l) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 9 / (36864 * Real.log x ^ 4) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem odd_index_harmonic_sum : S (fun l => HI 1 6 (2 * l - 1)) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 9 * Real.log x ^ 5 / 576 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem even_index_harmonic_sum : S (fun l => -HI 1 6 (2 * l)) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 9 * Real.log x ^ 5 / 576 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem odd_index_harmonic_restricted_sum : T (fun l => HI 1 6 (2 * l - 1)) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 9 / (576 * Real.log x ^ 4) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem even_index_harmonic_restricted_sum : T (fun l => -HI 1 6 (2 * l)) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 9 / (576 * Real.log x ^ 4) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem odd_index_zeta_sum : S (fun l => HI 3 6 (2 * l - 1)) ~[atTop]
    fun x : ℕ => (Z + alternatingZeta 3) ^ 3 * (x : ℝ) ^ 9 * Real.log x ^ 2 / 576 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem odd_index_zeta_restricted_sum : T (fun l => HI 3 6 (2 * l - 1)) ~[atTop]
    fun x : ℕ => (Z + alternatingZeta 3) ^ 3 * (x : ℝ) ^ 9 / (576 * Real.log x ^ 7) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem even_index_zeta_sum : S (fun l => -HI 3 6 (2 * l)) ~[atTop]
    fun x : ℕ => (Z - alternatingZeta 3) ^ 3 * (x : ℝ) ^ 9 * Real.log x ^ 2 / 576 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem even_index_zeta_restricted_sum : T (fun l => -HI 3 6 (2 * l)) ~[atTop]
    fun x : ℕ => (Z - alternatingZeta 3) ^ 3 * (x : ℝ) ^ 9 / (576 * Real.log x ^ 7) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (q := 3) (y := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.2.2
  norm_num [Nat.factorial] at h
  simpa [S, T, HI, Z] using h

private theorem negative_logarithm_exponent :
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 * ((-1 : ℝ) ^ (l - 1) * HI 1 2 l) ^ 2)
      ~[atTop] fun x : ℕ => (x : ℝ) ^ 3 / (12 * Real.log x ^ (-1 : ℤ)) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 2) (q := 3) (y := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa [HI] using h

end HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIsEquivalent

end MathlibExtTest.NumberTheory
