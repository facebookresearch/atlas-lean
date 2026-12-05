/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Connected.Clopen
import MathlibExt.Combinatorics.AP.Basic
import MathlibExt.Combinatorics.Enumerative.FriedAlternatingBinomialIdentity
import MathlibExt.Combinatorics.Enumerative.RepeatingDecimalRatio
import MathlibExt.Combinatorics.Enumerative.TriangularNearSquareBeattySqrtTwo

/-! # Tests for `MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour` -/

namespace MathlibExtTest.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour

open MetaMathlibExt

/-- Bala's binomial sum `a(n) = ∑ k ∈ range (n+1), C(2n+1,n+k+1)·(-2)^k`. -/
private def bala (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((2 * n + 1).choose (n + k + 1) : ℤ) * (-2) ^ k

-- Values: `a(0) = 1`, `a(1) = 1`, `a(3) = 13` are odd, while `a(2) = 4` is even.
example : bala 0 = 1 ∧ bala 1 = 1 ∧ bala 3 = 13 ∧ bala 2 = 4 := by
  simp only [bala]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

-- The odd values `a(0)`, `a(1)`, `a(3)` are `1` modulo `4`, by the theorem.
example : bala 0 % 4 = 1 := bala_binomial_sum_odd_imp_mod_four 0 (by decide)

example : bala 1 % 4 = 1 := bala_binomial_sum_odd_imp_mod_four 1 (by decide)

example : bala 3 % 4 = 1 := bala_binomial_sum_odd_imp_mod_four 3 (by decide)

-- The hypothesis is nontrivial: `a(2) = 4` is even, so the theorem does not apply at `n = 2`.
example : ¬Odd (bala 2) := by decide

-- Corollary: `a(3) - 1` is a multiple of `4`.
example : (4 : ℤ) ∣ bala 3 - 1 := by
  have h1 : bala 3 = 13 := by decide
  have h2 : bala 3 % 4 = 1 := bala_binomial_sum_odd_imp_mod_four 3 (by decide)
  omega

private abbrev partitionCount (k : ℕ) : ℕ := Fintype.card (Nat.Partition k)

private abbrev cubicPartitionSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, k ^ (3 : ℕ) * partitionCount k * partitionCount (n - k)

private abbrev signedDivisorConvolution (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    (∑ d ∈ j.divisors.filter Odd, (-1 : ℤ) ^ (j / d - 1)) * partitionCount (n - j)

-- Encode partitions by the four multiplicities of parts 1 through 4.
open Finset Nat.Partition in
private theorem small_partition_count (n : ℕ) (hn : n ≤ 4) :
    Fintype.card (Nat.Partition n) =
      ((univ : Finset (Fin 5 × Fin 3 × Fin 2 × Fin 2)).filter
        (fun t => (t.1 : ℕ) + 2 * t.2.1.val + 3 * t.2.2.1.val + 4 * t.2.2.2.val = n)).card := by
  let Counts := Fin 5 × Fin 3 × Fin 2 × Fin 2
  let weight (t : Counts) : ℕ := t.1.val + 2 * t.2.1.val + 3 * t.2.2.1.val + 4 * t.2.2.2.val
  have all_parts (p : Nat.Partition n) (i : ℕ) (hi : i ∈ p.parts) :
      i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    have hle := (Nat.Partition.le_of_mem_parts hi).trans hn
    have hpos := p.parts_pos hi
    omega
  have sum_counts (p : Nat.Partition n) : p.parts.count 1 + 2 * p.parts.count 2 +
      3 * p.parts.count 3 + 4 * p.parts.count 4 = n := by
    have hsum := Finset.sum_multiset_count p.parts
    rw [p.parts_sum] at hsum
    have hsubset : p.parts.toFinset ⊆ ({1, 2, 3, 4} : Finset ℕ) := by
      intro i hi
      simpa only [mem_insert, mem_singleton] using all_parts p i (Multiset.mem_toFinset.mp hi)
    rw [sum_subset hsubset (fun i _ hi => by
      rw [Multiset.count_eq_zero_of_notMem (fun h => hi (Multiset.mem_toFinset.mpr h)), zero_smul])]
      at hsum
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      at hsum
    simp only [smul_eq_mul] at hsum
    omega
  let encode (p : Nat.Partition n) : {t : Counts // weight t = n} :=
    let hs := sum_counts p
    ⟨(⟨p.parts.count 1, by omega⟩, ⟨p.parts.count 2, by omega⟩,
      ⟨p.parts.count 3, by omega⟩, ⟨p.parts.count 4, by omega⟩), hs⟩
  change Fintype.card (Nat.Partition n) = ((univ : Finset Counts).filter (weight · = n)).card
  rw [← Fintype.card_subtype]
  apply Fintype.card_of_bijective (f := encode)
  constructor
  · intro p q hpq
    have h := congrArg Subtype.val hpq
    have h1 := congrArg (fun t : Counts => t.1.val) h
    have h2 := congrArg (fun t : Counts => t.2.1.val) h
    have h3 := congrArg (fun t : Counts => t.2.2.1.val) h
    have h4 := congrArg (fun t : Counts => t.2.2.2.val) h
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro i
    by_cases hi : i ∈ p.parts ∨ i ∈ q.parts
    · have hh := hi.elim (all_parts p i) (all_parts q i)
      rcases hh with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · push Not at hi
      simp [Multiset.count_eq_zero_of_notMem hi.1, Multiset.count_eq_zero_of_notMem hi.2]
  · intro ⟨t, ht⟩
    let s : Multiset ℕ := Multiset.replicate t.1.val 1 + Multiset.replicate t.2.1.val 2 +
      Multiset.replicate t.2.2.1.val 3 + Multiset.replicate t.2.2.2.val 4
    have hs : s.sum = n := by
      simp only [s, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      simpa only [weight, mul_comm] using ht
    refine ⟨Nat.Partition.ofSums n s hs, Subtype.ext ?_⟩
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
      simp [encode, s, Multiset.count_add, Multiset.count_replicate]

private theorem partition_count_two : partitionCount 2 = 2 := by
  change Fintype.card (Nat.Partition 2) = 2
  rw [small_partition_count 2 (by decide)]
  decide +kernel

private theorem partition_count_three : partitionCount 3 = 3 := by
  change Fintype.card (Nat.Partition 3) = 3
  rw [small_partition_count 3 (by decide)]
  decide +kernel

private theorem partition_count_four : partitionCount 4 = 5 := by
  change Fintype.card (Nat.Partition 4) = 5
  rw [small_partition_count 4 (by decide)]
  decide +kernel

-- Direct enumeration gives partition counts 1, 1, 2, 3, 5 at 0 through 4.
-- The odd case sums to 2 + 16 + 81; the even cases to 1 + 16 and 3 + 32 + 81 + 320.
private theorem small_cubic_values :
    cubicPartitionSum 3 = 99 ∧ cubicPartitionSum 2 = 17 ∧ cubicPartitionSum 4 = 436 := by
  have h2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have h3 : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  have h4 : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  norm_num [cubicPartitionSum, h2, h3, h4, Finset.sum_insert, partitionCount,
    partition_count_two, partition_count_three, partition_count_four, Fintype.card_unique]

-- The signed divisor coefficients at 1, 2, 3, 4 are 1, -1, 2, -1.
-- They give a(3) = 2 - 1 + 2 and a(4) = 3 - 2 + 2 - 1.
example : signedDivisorConvolution 3 = 3 ∧ signedDivisorConvolution 4 = 2 := by
  have h1 : (1 : ℕ).divisors.filter Odd = {1} := by decide
  have h2 : (2 : ℕ).divisors.filter Odd = {1} := by decide
  have h3 : (3 : ℕ).divisors.filter Odd = {1, 3} := by decide
  have h4 : (4 : ℕ).divisors.filter Odd = {1} := by decide
  simp only [signedDivisorConvolution, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [h1, h2, h3, h4, Finset.filter_singleton, Finset.sum_insert, partitionCount,
    partition_count_two, partition_count_three, Fintype.card_unique, odd_one]

-- 17/2 is a half-integer and 436/4 is integral.
example : 2 * Int.fract ((cubicPartitionSum 2 : ℚ) / 2) = 1 ∧
    2 * Int.fract ((cubicPartitionSum 4 : ℚ) / 4) = 0 := by
  rw [small_cubic_values.2.1, small_cubic_values.2.2]
  change 2 * Int.fract ((↑(17 : ℕ) : ℚ) / ↑(2 : ℕ)) = 1 ∧
    2 * Int.fract ((↑(436 : ℕ) : ℚ) / ↑(4 : ℕ)) = 0
  rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
  norm_num

example : 3 ∣ cubicPartitionSum 3 :=
  (bala_somos_partition_parity 1 3 (by decide) (by decide)).1 (by decide)

example : Odd (cubicPartitionSum 2 / 1) ∧ ¬ Odd (cubicPartitionSum 4 / 2) := by
  refine ⟨(bala_somos_partition_parity 1 1 (by decide) (by decide)).2.1.2.mpr ?_, ?_⟩
  · simp [Fintype.card_unique, odd_one]
  · intro h
    exact (by decide : ¬ Odd (2 : ℕ))
      ((bala_somos_partition_parity 1 2 (by decide) (by decide)).2.1.2.mp h).1

example : Odd (signedDivisorConvolution 3) :=
  (bala_somos_partition_parity 1 3 (by decide) (by decide)).2.2.1.mpr
    ⟨by decide, by change Odd (partitionCount 3); rw [partition_count_three]; decide⟩

example : 2 * Int.fract ((cubicPartitionSum 2 : ℚ) / 2) = 1 :=
  (bala_somos_partition_parity 1 2 (by decide) (by decide)).2.2.2.mpr
    ⟨by decide, by decide, by simp [Fintype.card_unique, odd_one]⟩

end MathlibExtTest.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour
