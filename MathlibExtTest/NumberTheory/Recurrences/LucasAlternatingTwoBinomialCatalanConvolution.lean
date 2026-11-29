/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.DixonSummation
import MathlibExt.NumberTheory.Recurrences.HyperFibonacciBinomial
import MathlibExt.NumberTheory.Recurrences.LucasAlternatingTwoBinomialCatalanConvolution
import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition

/-! # Tests for the alternating two-binomial Catalan convolution -/

open Finset MetaMathlibExt
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted (two_mul_lucasU_add)

-- Compute both sides independently. At (2, 1, 1) the outer terms vanish. A negative first
-- parameter gives an empty sum; a negative second or third parameter makes every term zero.
example :
    let evaluatesTo (a b c : ℤ) (v : ℚ) : Prop :=
      (∑ j ∈ Icc (-a) a, (-1 : ℚ) ^ j * invFact (a + j) * invFact (a - j) *
        invFact (b + j) * invFact (b - j) * invFact (c + j) * invFact (c - j)) = v ∧
        extFact (a + b + c) * invFact (a + b) * invFact (a + c) * invFact (b + c) *
          invFact a * invFact b * invFact c = v
    evaluatesTo 2 1 1 (1 / 6) ∧ evaluatesTo (-1) 2 2 0 ∧
      evaluatesTo 2 (-1) 2 0 ∧ evaluatesTo 2 2 (-1) 0 := by
  have h0 : invFact 0 = 1 := by simpa using invFact_natCast 0
  have h1 : invFact 1 = 1 := by simpa using invFact_natCast 1
  have h2 : invFact 2 = 1 / 2 := (invFact_natCast 2).trans (by norm_num [Nat.factorial])
  have h3 : invFact 3 = 1 / 6 := (invFact_natCast 3).trans (by norm_num [Nat.factorial])
  have h4 : extFact 4 = 24 := by simpa [Nat.factorial] using extFact_natCast 4
  norm_num [Int.Icc_eq_finset_map, sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, sum_range_succ, Nat.factorial,
    invFact_of_neg, h0, h1, h2, h3, h4]

-- A client checks that the public Dixon formula applies even for a negative second parameter.
example :
    ∑ j ∈ Icc (-2 : ℤ) 2, (-1 : ℚ) ^ j * invFact (2 + j) * invFact (2 - j) *
      invFact (-1 + j) * invFact (-1 - j) * invFact (2 + j) * invFact (2 - j) = 0 := by
  rw [dixon_summation_invFact 2 (-1) 2]
  simp

private abbrev testParams (p : ℤ) : LucasSequenceParams := ⟨p, -1, by decide⟩

-- The binomial formula supplies U₁; the first two hyper-Fibonacci values give U₂ and U₃
-- without reducing any higher-order sequence or even the Lucas parameter projections.
private theorem lucasSmallValues (p : ℤ) (hp : p ≠ 0) :
    lucasU (testParams p) 0 = 0 ∧ lucasU (testParams p) 1 = 1 ∧
      lucasU (testParams p) 2 = p ∧ lucasU (testParams p) 3 = p ^ 2 + 1 ∧
      lucasV (testParams p) 0 = 2 ∧ lucasV (testParams p) 1 = p := by
  have h1 : lucasU (testParams p) 1 = 1 := by
    simpa [sum_range_succ] using lucasU_eq_sum_choose (testParams p) (r := 1) (by decide)
  obtain ⟨ha, hb⟩ := generalizedHyperFibonacci_zero_one p 0 1 1
  have h2q : (0 : ℚ) = (lucasU (testParams p) 2 : ℚ) - p := by
    simpa [sum_range_succ, ha, generalizedPFibonacci_zero_one, h1] using
      generalizedHyperFibonacci_sub_eq_sub p 0 1 hp 1 1 (by decide) (by decide)
  have h2 : lucasU (testParams p) 2 = p := by exact_mod_cast (sub_eq_zero.mp h2q.symm)
  have h3q : (1 : ℚ) = (lucasU (testParams p) 3 : ℚ) - (p : ℚ) ^ 2 := by
    simpa [sum_range_succ, hb, generalizedPFibonacci_zero_one, h1] using
      generalizedHyperFibonacci_sub_eq_sub p 0 1 hp 1 2 (by decide) (by decide)
  have h3 : lucasU (testParams p) 3 = p ^ 2 + 1 := by
    have hq := eq_add_of_sub_eq h3q.symm
    rw [add_comm] at hq
    exact_mod_cast hq
  have h0 : lucasU (testParams p) 0 = 0 := by
    have hc := lucasU_cassini (testParams p) 0
    change lucasU (testParams p) 1 ^ 2 - lucasU (testParams p) 0 * lucasU (testParams p) 2 = _ at hc
    rw [h1, h2, one_pow, pow_zero] at hc
    exact (mul_eq_zero.mp (by omega : lucasU (testParams p) 0 * p = 0)).resolve_right hp
  have hv1 : lucasV (testParams p) 1 = p := by
    simpa [h1, h2] using (lucasU_two_mul_eq_lucasU_mul_lucasV (testParams p) 1).symm
  have hv0 : lucasV (testParams p) 0 = 2 := by
    simpa [h0, h1] using (two_mul_lucasU_add (testParams p) 1 0).symm
  exact ⟨h0, h1, h2, h3, hv0, hv1⟩

-- Compute the sum and the closed form independently, with odd `n` and Pell parameters.
example :
    (∑ k ∈ range (2 * 1 + 1), (-1 : ℤ) ^ k *
        ((2 * 1).choose k * (4 * 1).choose (2 * k) * catalan k * catalan (2 * 1 - k) : ℤ) *
        lucasU (testParams 2) (2 * 1 - k) * lucasV (testParams 2) k) = -16 ∧
      (-1 : ℤ) ^ (1 : ℕ) * ((3 * 1 + 1).choose 1 * catalan 1 * catalan (2 * 1) : ℤ) *
        lucasU (testParams 2) (2 * 1) = -16 := by
  obtain ⟨h0, h1, h2, _, hv0, hv1⟩ := lucasSmallValues 2 (by decide)
  constructor <;>
    norm_num [sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose,
      h0, h1, h2, hv0, hv1]

-- Check the positive sign at even `n` with Fibonacci parameters, again without the new theorem.
example :
    (∑ k ∈ range (2 * 2 + 1), (-1 : ℤ) ^ k *
        ((2 * 2).choose k * (4 * 2).choose (2 * k) * catalan k * catalan (2 * 2 - k) : ℤ) *
        lucasU (testParams 1) (2 * 2 - k) * lucasV (testParams 1) k) = 1764 ∧
      (-1 : ℤ) ^ (2 : ℕ) * ((3 * 2 + 1).choose 2 * catalan 2 * catalan (2 * 2) : ℤ) *
        lucasU (testParams 1) (2 * 2) = 1764 := by
  obtain ⟨h0, h1, h2, h3, hv0, hv1⟩ := lucasSmallValues 1 (by decide)
  have ha := (generalizedHyperFibonacci_zero_one 1 0 1 2).1
  have h4q := generalizedHyperFibonacci_sub_eq_sub 1 0 1 (by decide) 2 2 (by decide) (by decide)
  norm_num [sum_range_succ, ha, generalizedPFibonacci_zero_one, h1, h3] at h4q
  have h4 : lucasU (testParams 1) 4 = 3 := by exact_mod_cast (sub_eq_zero.mp h4q.symm)
  have hv2 : lucasV (testParams 1) 2 = 3 := by
    have h := two_mul_lucasU_add (testParams 1) 1 2
    norm_num [h1, h2, h3, hv1] at h
    omega
  have hv3 : lucasV (testParams 1) 3 = 4 := by
    have h := two_mul_lucasU_add (testParams 1) 1 3
    norm_num [h1, h3, h4, hv1] at h
    omega
  constructor <;>
    norm_num [sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose,
      h0, h1, h2, h3, h4, hv0, hv1, hv2, hv3]

-- The public theorem also evaluates the single summand at the endpoint `n = 0`.
example :
    ∑ k ∈ range (2 * 0 + 1), (-1 : ℤ) ^ k *
      ((2 * 0).choose k * (4 * 0).choose (2 * k) * catalan k * catalan (2 * 0 - k) : ℤ) *
      lucasU (testParams (-2)) (2 * 0 - k) * lucasV (testParams (-2)) k = 0 := by
  rw [lucasU_lucasV_sum_choose_sq_catalan_alternating]
  norm_num [(lucasSmallValues (-2) (by decide)).1]
