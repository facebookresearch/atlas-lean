/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.DixonSummation
import MathlibExt.NumberTheory.LucasSequenceInitialValues
import MathlibExt.NumberTheory.Recurrences.LucasAlternatingTwoBinomialCatalanConvolution

/-! # Tests for the alternating two-binomial Catalan convolution -/

open Finset MetaMathlibExt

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

-- Compute the sum and the closed form independently, with odd `n` and Pell parameters.
example :
    (∑ k ∈ range (2 * 1 + 1), (-1 : ℤ) ^ k *
        ((2 * 1).choose k * (4 * 1).choose (2 * k) * catalan k * catalan (2 * 1 - k) : ℤ) *
        lucasU ⟨2, -1, by decide⟩ (2 * 1 - k) * lucasV ⟨2, -1, by decide⟩ k) = -16 ∧
      (-1 : ℤ) ^ (1 : ℕ) * ((3 * 1 + 1).choose 1 * catalan 1 * catalan (2 * 1) : ℤ) *
        lucasU ⟨2, -1, by decide⟩ (2 * 1) = -16 := by
  obtain ⟨⟨u0, u1, us⟩, ⟨v0, v1, _⟩⟩ := lucasU_lucasV_initial_and_recurrence 2 (-1) (by decide)
  have u2 := us 0
  norm_num [u0, u1] at u2
  constructor <;>
    norm_num [sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose,
      u0, u1, u2, v0, v1]

-- Check the positive sign at even `n` with Fibonacci parameters, again without the new theorem.
example :
    (∑ k ∈ range (2 * 2 + 1), (-1 : ℤ) ^ k *
        ((2 * 2).choose k * (4 * 2).choose (2 * k) * catalan k * catalan (2 * 2 - k) : ℤ) *
        lucasU ⟨1, -1, by decide⟩ (2 * 2 - k) * lucasV ⟨1, -1, by decide⟩ k) = 1764 ∧
      (-1 : ℤ) ^ (2 : ℕ) * ((3 * 2 + 1).choose 2 * catalan 2 * catalan (2 * 2) : ℤ) *
        lucasU ⟨1, -1, by decide⟩ (2 * 2) = 1764 := by
  obtain ⟨⟨u0, u1, us⟩, ⟨v0, v1, vs⟩⟩ := lucasU_lucasV_initial_and_recurrence 1 (-1) (by decide)
  have u2 := us 0
  norm_num [u0, u1] at u2
  have u3 := us 1
  norm_num [u1, u2] at u3
  have u4 := us 2
  norm_num [u2, u3] at u4
  have v2 := vs 0
  norm_num [v0, v1] at v2
  have v3 := vs 1
  norm_num [v1, v2] at v3
  constructor <;>
    norm_num [sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose,
      u0, u1, u2, u3, u4, v0, v1, v2, v3]

-- The public theorem also evaluates the single summand at the endpoint `n = 0`.
example :
    ∑ k ∈ range (2 * 0 + 1), (-1 : ℤ) ^ k *
      ((2 * 0).choose k * (4 * 0).choose (2 * k) * catalan k * catalan (2 * 0 - k) : ℤ) *
      lucasU ⟨-2, -1, by decide⟩ (2 * 0 - k) * lucasV ⟨-2, -1, by decide⟩ k = 0 := by
  rw [lucasU_lucasV_sum_choose_sq_catalan_alternating]
  norm_num [(lucasU_lucasV_initial_and_recurrence (-2) (-1) (by decide)).1.1]
