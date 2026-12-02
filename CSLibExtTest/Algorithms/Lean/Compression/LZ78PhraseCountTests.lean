/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Compression.LZ78PhraseCount

/-!
# Tests: the LZ78 phrase-count bound

The bound applied to every binary word of length `2 ^ 15` and every ternary word of length
`3 ^ 8`; the Ziv–Lempel word `0 1 00 01 10 11`, parsed into all six nonempty binary words of
length at most two, with its counting inequality; a constant sequence; a period-two prefix
whose final phrase repeats; and counterexamples for positivity of `(1 - ε_n) log_k n`
(a word of length one) and `0 < p` (period `0`). The correction term and the generic
distinct-parsing bound are tested in `MathlibExtTest.InformationTheory.DistinctParsing`.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LZ78PhraseCountTests

open Cslib.Algorithms.Lean MathlibExt.InformationTheory Filter

/-- Every binary word of length `2 ^ 15` has at most `2 ^ 15 / 5`, that is at most `6553`,
LZ78 phrases. -/
theorem lz78PhraseCount_binary_two_pow (x : List Bool) (hx : x.length = 2 ^ 15) :
    (LZ78.parse x).length ≤ 6553 := by
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  have hlog : Real.logb ((2 : ℕ) : ℝ) ((2 ^ 15 : ℕ) : ℝ) = 15 := by
    have hcast : ((2 ^ 15 : ℕ) : ℝ) = (2 : ℝ) ^ 15 := by norm_cast
    have hbase : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
    rw [hbase, hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have heps : DistinctParsing.phraseCountEps 2 (2 ^ 15) = 2 / 3 := by
    have hcast : ((2 ^ 15 : ℕ) : ℝ) = (2 : ℝ) ^ 15 := by norm_cast
    have hbase : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
    have h16 : (2 : ℝ) * (2 : ℝ) ^ 15 = (2 : ℝ) ^ 16 := by ring
    have h4 : ((16 : ℕ) : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    have hpow : ∀ n : ℕ, Real.logb (2 : ℝ) ((2 : ℝ) ^ n) = (n : ℝ) := fun n => by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    unfold DistinctParsing.phraseCountEps
    rw [hbase, hcast, h16, hpow, hpow, h4, hpow]
    norm_num
  have hpos5 : (1 - DistinctParsing.phraseCountEps 2 (2 ^ 15)) *
      Real.logb ((2 : ℕ) : ℝ) ((2 ^ 15 : ℕ) : ℝ) = 5 := by
    rw [heps, hlog]
    norm_num
  have hpos : 0 < (1 - DistinctParsing.phraseCountEps (Fintype.card Bool) x.length) *
      Real.logb (Fintype.card Bool) x.length := by
    rw [hcard, hx, hpos5]
    norm_num
  have h := LZ78.length_parse_lt_div x hpos
  rw [hcard, hx, hpos5] at h
  have hlt : ((LZ78.parse x).length : ℝ) < 6554 := lt_trans h (by norm_num)
  have hfin : (LZ78.parse x).length < 6554 := by exact_mod_cast hlt
  omega

/-- The Ziv–Lempel word `0 1 00 01 10 11`, in which every nonempty binary word of length at most two
occurs once: the LZ78 parse has `6` phrases of total length `10`. -/
theorem lz78PhraseCount_zl_parse :
    LZ78.parse [false, true, false, false, false, true, true, false, true, true] =
      [[false], [true], [false, false], [false, true], [true, false], [true, true]] := by
  decide

/-- The distinct-parsing inequality on the Ziv–Lempel word at `m = 3`: `3 · 6 ≤ 10 + 2 · 2 ^ 3`. -/
theorem lz78PhraseCount_zl_mul :
    3 * (LZ78.parse [false, true, false, false, false, true, true, false, true, true]).length ≤
      [false, true, false, false, false, true, true, false, true, true].length +
        2 * Fintype.card Bool ^ 3 := by
  exact LZ78.mul_length_parse_le Fintype.card_bool.ge _ 3

/-- Positivity of `(1 - ε_n) log_k n` is needed: the word `[true]` has one phrase while the
right side of the bound at `n = 1` is `1 / 0 = 0`. -/
theorem lz78PhraseCount_length_one :
    ¬ ((LZ78.parse [true]).length : ℝ) < ([true].length : ℝ) /
      ((1 - DistinctParsing.phraseCountEps (Fintype.card Bool) [true].length) *
        Real.logb (Fintype.card Bool) [true].length) := by
  have hparse : (LZ78.parse [true]).length = 1 := by decide
  have hlen : [true].length = 1 := rfl
  have heps3 : DistinctParsing.phraseCountEps (Fintype.card Bool) 0 = 0 ∧
      DistinctParsing.phraseCountEps (Fintype.card Bool) 1 = 0 ∧
      DistinctParsing.phraseCountEps 1 1 = 0 := by
    have h0 : ∀ b : ℝ, Real.logb b 0 = 0 := fun b => by
      unfold Real.logb
      rw [Real.log_zero, zero_div]
    have h1 : ∀ b : ℝ, Real.logb b 1 = 0 := fun b => by
      unfold Real.logb
      rw [Real.log_one, zero_div]
    have hb : ∀ x : ℝ, Real.logb 1 x = 0 := fun x => by
      unfold Real.logb
      rw [Real.log_one, div_zero]
    have c0 : ((0 : ℕ) : ℝ) = 0 := by norm_cast
    have c1 : ((1 : ℕ) : ℝ) = 1 := by norm_cast
    refine ⟨?_, ?_, ?_⟩ <;> unfold DistinctParsing.phraseCountEps
    · rw [c0, h0, div_zero]
    · rw [c1, h1, div_zero]
    · rw [c1, hb, hb, div_zero]
  have heps := heps3.2.1
  rw [hparse, hlen, heps]
  have hlog : Real.logb ((Fintype.card Bool : ℕ) : ℝ) ((1 : ℕ) : ℝ) = 0 := by
    have c1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_cast
    rw [c1]
    unfold Real.logb
    rw [Real.log_one, zero_div]
  rw [hlog]
  norm_num

/-- A constant sequence: the first `10` symbols parse into `4` phrases of lengths `1, 2, 3, 4`,
within the bound `√(2 · 1 · 10) + 1`. -/
theorem lz78PhraseCount_constant :
    LZ78.parse ((List.range 10).map fun _ => true) =
        [[true], [true, true], [true, true, true], [true, true, true, true]] ∧
      ((LZ78.parse ((List.range 10).map fun _ => true)).length : ℝ) ≤
        Real.sqrt (2 * (1 : ℕ) * (10 : ℕ)) + 1 := by
  refine ⟨by decide, ?_⟩
  exact LZ78.length_parse_le_of_periodic (fun _ => rfl) one_pos 10

/-- A repeated final phrase: the period-two prefix `0 1 0` parses as `[0], [1], [0]`, and its
distinct-parsing inequality at `m = 2` reads `2 · 3 ≤ 3 + 2 · 2 ^ 2`. -/
theorem lz78PhraseCount_period_two_parse :
    LZ78.parse [false, true, false] = [[false], [true], [false]] ∧
      2 * (LZ78.parse [false, true, false]).length ≤
        [false, true, false].length + 2 * Fintype.card Bool ^ 2 := by
  refine ⟨by decide, ?_⟩
  exact LZ78.mul_length_parse_le Fintype.card_bool.ge _ 2

/-- A positive period is needed: every `s` has period `0`, and the identity sequence parses
`0 1 2` into `3` phrases, more than `√(2 · 0 · 3) + 1 = 1`. -/
theorem lz78PhraseCount_period_zero :
    Function.Periodic (id : ℕ → ℕ) 0 ∧
      ¬ ((LZ78.parse ((List.range 3).map id)).length : ℝ) ≤
        Real.sqrt (2 * (0 : ℕ) * (3 : ℕ)) + 1 := by
  refine ⟨fun _ => rfl, ?_⟩
  have hparse : (LZ78.parse ((List.range 3).map id)).length = 3 := by decide
  rw [hparse]
  norm_num [Real.sqrt_zero]

/-- Every ternary word of length `3 ^ 8` has at most `3 ^ 8 / 2`, that is at most `3280`,
LZ78 phrases, since `(1 - ε) log_3 (3 ^ 8) = 2`. -/
theorem lz78PhraseCount_ternary_three_pow (x : List (Fin 3)) (hx : x.length = 3 ^ 8) :
    (LZ78.parse x).length ≤ 3280 := by
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have h8 : Real.logb ((3 : ℕ) : ℝ) ((3 ^ 8 : ℕ) : ℝ) = 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have heps : DistinctParsing.phraseCountEps (Fintype.card (Fin 3)) x.length = 3 / 4 := by
    rw [hcard, hx]
    have h398 : (3 : ℕ) * 3 ^ 8 = 3 ^ 9 := by norm_num
    have h9 : Real.logb ((3 : ℕ) : ℝ) (((3 : ℕ) : ℝ) * ((3 ^ 8 : ℕ) : ℝ)) = 9 := by
      rw [← Nat.cast_mul, h398, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have h2 : Real.logb ((3 : ℕ) : ℝ) 9 = 2 := by
      have h93 : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [h93, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    simp only [DistinctParsing.phraseCountEps]
    rw [h9, h2, h8]
    norm_num
  have hlog : Real.logb (Fintype.card (Fin 3)) x.length = 8 := by
    rw [hcard, hx]
    exact h8
  have hpos : 0 < (1 - DistinctParsing.phraseCountEps (Fintype.card (Fin 3)) x.length) *
      Real.logb (Fintype.card (Fin 3)) x.length := by
    rw [heps, hlog]
    norm_num
  have hbound := LZ78.length_parse_lt_div x hpos
  have hlen : ((3 ^ 8 : ℕ) : ℝ) = 6561 := by norm_num
  rw [heps, hlog, hx, hlen] at hbound
  have hlt : ((LZ78.parse x).length : ℝ) < 3281 := lt_trans hbound (by norm_num)
  have hfin : (LZ78.parse x).length < 3281 := by exact_mod_cast hlt
  omega

#print axioms LZ78.mul_length_parse_le
#print axioms LZ78.length_parse_lt_div
#print axioms LZ78.length_parse_le_of_periodic
#print axioms lz78PhraseCount_binary_two_pow
#print axioms lz78PhraseCount_zl_parse
#print axioms lz78PhraseCount_zl_mul
#print axioms lz78PhraseCount_length_one
#print axioms lz78PhraseCount_constant
#print axioms lz78PhraseCount_period_two_parse
#print axioms lz78PhraseCount_period_zero
#print axioms lz78PhraseCount_ternary_three_pow

end Cslib.Algorithms.Lean.LZ78PhraseCountTests
