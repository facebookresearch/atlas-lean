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

The value of the correction term at `k = 2`, `n = 2 ^ 15` and at `k = 3`, `n = 3 ^ 8`, and
the convention `0` where `log_k n = 0`; the bound applied to every binary word of length
`2 ^ 15` and every ternary word of length `3 ^ 8`; the Ziv–Lempel word
`0 1 00 01 10 11`, parsed into all six nonempty binary words of length at most
two; a constant sequence; a period-two prefix whose final phrase repeats;
and one counterexample for each of the hypotheses `2 ≤ k` (a one-letter alphabet),
positivity of `(1 - ε_n) log_k n` (a word of length one), distinct phrases (repeated phrases),
`0 < p` (period `0`) and `2 ≤ k` for eventual positivity (`k = 1`).
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LZ78PhraseCountTests

open Cslib.Algorithms.Lean Filter

/-- `log_2 2 ^ 15 = 15`. -/
theorem lz78PhraseCount_logb_two_pow : Real.logb ((2 : ℕ) : ℝ) ((2 ^ 15 : ℕ) : ℝ) = 15 := by
  have hcast : ((2 ^ 15 : ℕ) : ℝ) = (2 : ℝ) ^ 15 := by norm_cast
  have hbase : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
  rw [hbase, hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- The correction term at `k = 2` and `n = 2 ^ 15`: `log_2 (2 n) = 16`, `log_2 16 = 4`, so
`ε = 2 (1 + 4) / 15 = 2 / 3`. -/
theorem lz78PhraseCount_eps_two_pow : LZ78.phraseCountEps 2 (2 ^ 15) = 2 / 3 := by
  have hcast : ((2 ^ 15 : ℕ) : ℝ) = (2 : ℝ) ^ 15 := by norm_cast
  have hbase : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
  have h16 : (2 : ℝ) * (2 : ℝ) ^ 15 = (2 : ℝ) ^ 16 := by ring
  have h4 : ((16 : ℕ) : ℝ) = (2 : ℝ) ^ 4 := by norm_num
  have hpow : ∀ n : ℕ, Real.logb (2 : ℝ) ((2 : ℝ) ^ n) = (n : ℝ) := fun n => by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  unfold LZ78.phraseCountEps
  rw [hbase, hcast, h16, hpow, hpow, h4, hpow]
  norm_num

/-- With Mathlib's conventions the correction term is `0` where `log_k n = 0`: at `n = 0`,
at `n = 1`, and for the degenerate base `k = 1`. -/
theorem lz78PhraseCount_eps_zero_of_logb_zero (k n : ℕ) :
    LZ78.phraseCountEps k 0 = 0 ∧ LZ78.phraseCountEps k 1 = 0 ∧ LZ78.phraseCountEps 1 n = 0 := by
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
  refine ⟨?_, ?_, ?_⟩ <;> unfold LZ78.phraseCountEps
  · rw [c0, h0, div_zero]
  · rw [c1, h1, div_zero]
  · rw [c1, hb, hb, div_zero]

/-- At `k = 2` and `n = 2 ^ 15`, `(1 - ε_n) log_2 n = 5 > 0`, so the positivity hypothesis of
the phrase-count bound is satisfiable. -/
theorem lz78PhraseCount_pos_two_pow :
    (1 - LZ78.phraseCountEps 2 (2 ^ 15)) * Real.logb ((2 : ℕ) : ℝ) ((2 ^ 15 : ℕ) : ℝ) = 5 := by
  rw [lz78PhraseCount_eps_two_pow, lz78PhraseCount_logb_two_pow]
  norm_num

/-- Every binary word of length `2 ^ 15` has at most `2 ^ 15 / 5`, that is at most `6553`,
LZ78 phrases. -/
theorem lz78PhraseCount_binary_two_pow (x : List Bool) (hx : x.length = 2 ^ 15) :
    (LZ78.parse x).length ≤ 6553 := by
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  have hpos : 0 < (1 - LZ78.phraseCountEps (Fintype.card Bool) x.length) *
      Real.logb (Fintype.card Bool) x.length := by
    rw [hcard, hx, lz78PhraseCount_pos_two_pow]
    norm_num
  have h := LZ78.length_parse_le_div x hpos
  rw [hcard, hx, lz78PhraseCount_pos_two_pow] at h
  have hlt : (LZ78.parse x).length < 6554 := by
    have h' : ((LZ78.parse x).length : ℝ) < 6554 := lt_of_le_of_lt h (by norm_num)
    exact_mod_cast h'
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

/-- The distinct-parsing inequality allows the empty word among distinct words:
`2 · 3 ≤ 2 + 2 · 2 ^ 2` for `[], [0], [1]`. -/
theorem lz78PhraseCount_nodup_empty_word :
    2 * [[], [false], [true]].length ≤ [[], [false], [true]].flatten.length +
      2 * Fintype.card Bool ^ 2 := by
  exact LZ78.mul_length_le_of_nodup Fintype.card_bool.ge (by decide) 2

/-- Two letters are needed: over the one-letter alphabet `Unit`, the single word `()` has
`4 · 1 > 1 + 2 · 1 ^ 4`. -/
theorem lz78PhraseCount_one_letter :
    ¬ 4 * [[()]].length ≤ [[()]].flatten.length + 2 * Fintype.card Unit ^ 4 := by
  rw [show [[()]].length = 1 from rfl, show [[()]].flatten.length = 1 from rfl,
    Fintype.card_unit]
  decide

/-- Positivity of `(1 - ε_n) log_k n` is needed: the word `[true]` has one phrase while the
right side of the bound at `n = 1` is `1 / 0 = 0`. -/
theorem lz78PhraseCount_length_one :
    ¬ ((LZ78.parse [true]).length : ℝ) ≤ ([true].length : ℝ) /
      ((1 - LZ78.phraseCountEps (Fintype.card Bool) [true].length) *
        Real.logb (Fintype.card Bool) [true].length) := by
  have hparse : (LZ78.parse [true]).length = 1 := by decide
  have h1 : [true].length = 1 := rfl
  have heps := (lz78PhraseCount_eps_zero_of_logb_zero (Fintype.card Bool) 1).2.1
  rw [hparse, h1, heps]
  have hlog : Real.logb ((Fintype.card Bool : ℕ) : ℝ) ((1 : ℕ) : ℝ) = 0 := by
    have c1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_cast
    rw [c1]
    unfold Real.logb
    rw [Real.log_one, zero_div]
  rw [hlog]
  norm_num

/-- Distinct phrases are needed: `2 ^ 15` copies of the word `[true]` have total length
`2 ^ 15`, more than the `2 ^ 15 / 5` the bound allows. -/
theorem lz78PhraseCount_repeated :
    ¬ ((List.replicate (2 ^ 15) [true]).length : ℝ) ≤
      (List.replicate (2 ^ 15) [true]).flatten.length /
        ((1 - LZ78.phraseCountEps (Fintype.card Bool)
          (List.replicate (2 ^ 15) [true]).flatten.length) *
          Real.logb (Fintype.card Bool) (List.replicate (2 ^ 15) [true]).flatten.length) := by
  have hlen : (List.replicate (2 ^ 15) [true]).length = 2 ^ 15 := List.length_replicate
  have hflat : (List.replicate (2 ^ 15) [true]).flatten.length = 2 ^ 15 := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate]
    simp
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  rw [hlen, hflat, hcard, lz78PhraseCount_pos_two_pow]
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

/-- Eventual positivity needs `2 ≤ k`: for `k = 1`, `log_1 n = 0` for every `n`. -/
theorem lz78PhraseCount_base_one :
    ¬ ∀ᶠ n in atTop, 0 < (1 - LZ78.phraseCountEps 1 n) * Real.logb 1 n := by
  have h0 : ∀ x : ℝ, Real.logb 1 x = 0 := fun x => by
    unfold Real.logb
    rw [Real.log_one, div_zero]
  intro hev
  obtain ⟨n, hn⟩ := hev.exists
  rw [h0] at hn
  simp at hn

/-- Eventual positivity at `k = 2`, the instance used with the bound on binary words. -/
theorem lz78PhraseCount_eventually_two :
    ∀ᶠ n in atTop, 0 < (1 - LZ78.phraseCountEps 2 n) * Real.logb 2 n := by
  have h := LZ78.eventually_one_sub_phraseCountEps_mul_logb_pos (k := 2) le_rfl
  simpa using h

/-- The correction term tends to `0` for the binary alphabet. -/
theorem lz78PhraseCount_tendsto_two :
    Tendsto (LZ78.phraseCountEps 2) atTop (nhds 0) := by
  exact LZ78.tendsto_phraseCountEps 2

/-- Every list of pairwise distinct binary words of total length `2 ^ 15` has at most `6553`
entries. -/
theorem lz78PhraseCount_nodup_two_pow (ws : List (List Bool)) (hws : ws.Nodup)
    (hn : ws.flatten.length = 2 ^ 15) : ws.length ≤ 6553 := by
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  have hpos : 0 < (1 - LZ78.phraseCountEps (Fintype.card Bool) ws.flatten.length) *
      Real.logb (Fintype.card Bool) ws.flatten.length := by
    rw [hcard, hn, lz78PhraseCount_pos_two_pow]
    norm_num
  have h := LZ78.length_le_div_of_nodup hws hpos
  rw [hcard, hn, lz78PhraseCount_pos_two_pow] at h
  have hlt : ws.length < 6554 := by
    have h' : (ws.length : ℝ) < 6554 := lt_of_le_of_lt h (by norm_num)
    exact_mod_cast h'
  omega

/-- The correction term at `k = 3` and `n = 3 ^ 8`: `log_3 (3 n) = 9`, `log_3 9 = 2`, so
`ε = 2 (1 + 2) / 8 = 3 / 4`. Together with the `k = 2` value this pins the base `k` of every
logarithm in `phraseCountEps`. -/
theorem lz78PhraseCount_eps_three_pow : LZ78.phraseCountEps 3 (3 ^ 8) = 3 / 4 := by
  have h8 : Real.logb ((3 : ℕ) : ℝ) ((3 ^ 8 : ℕ) : ℝ) = 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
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
  simp only [LZ78.phraseCountEps]
  rw [h9, h2, h8]
  norm_num

/-- Every ternary word of length `3 ^ 8` has at most `3 ^ 8 / 2`, that is at most `3280`,
LZ78 phrases, since `(1 - ε) log_3 (3 ^ 8) = 2`. -/
theorem lz78PhraseCount_ternary_three_pow (x : List (Fin 3)) (hx : x.length = 3 ^ 8) :
    (LZ78.parse x).length ≤ 3280 := by
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have h8 : Real.logb ((3 : ℕ) : ℝ) ((3 ^ 8 : ℕ) : ℝ) = 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have heps : LZ78.phraseCountEps (Fintype.card (Fin 3)) x.length = 3 / 4 := by
    rw [hcard, hx]
    exact lz78PhraseCount_eps_three_pow
  have hlog : Real.logb (Fintype.card (Fin 3)) x.length = 8 := by
    rw [hcard, hx]
    exact h8
  have hpos : 0 < (1 - LZ78.phraseCountEps (Fintype.card (Fin 3)) x.length) *
      Real.logb (Fintype.card (Fin 3)) x.length := by
    rw [heps, hlog]
    norm_num
  have hbound := LZ78.length_parse_le_div x hpos
  have hlen : ((3 ^ 8 : ℕ) : ℝ) = 6561 := by norm_num
  rw [heps, hlog, hx, hlen] at hbound
  norm_num at hbound
  have hlt : ((LZ78.parse x).length : ℝ) < 3281 := by linarith
  have hfin : (LZ78.parse x).length < 3281 := by exact_mod_cast hlt
  omega

#print axioms LZ78.mul_length_le_of_nodup
#print axioms LZ78.mul_length_parse_le
#print axioms LZ78.tendsto_phraseCountEps
#print axioms LZ78.eventually_one_sub_phraseCountEps_mul_logb_pos
#print axioms LZ78.length_le_div_of_nodup
#print axioms LZ78.length_parse_le_div
#print axioms LZ78.length_parse_le_of_periodic
#print axioms lz78PhraseCount_logb_two_pow
#print axioms lz78PhraseCount_eps_two_pow
#print axioms lz78PhraseCount_eps_zero_of_logb_zero
#print axioms lz78PhraseCount_pos_two_pow
#print axioms lz78PhraseCount_binary_two_pow
#print axioms lz78PhraseCount_zl_parse
#print axioms lz78PhraseCount_zl_mul
#print axioms lz78PhraseCount_nodup_empty_word
#print axioms lz78PhraseCount_one_letter
#print axioms lz78PhraseCount_length_one
#print axioms lz78PhraseCount_repeated
#print axioms lz78PhraseCount_constant
#print axioms lz78PhraseCount_period_two_parse
#print axioms lz78PhraseCount_period_zero
#print axioms lz78PhraseCount_base_one
#print axioms lz78PhraseCount_eventually_two
#print axioms lz78PhraseCount_tendsto_two
#print axioms lz78PhraseCount_nodup_two_pow
#print axioms lz78PhraseCount_eps_three_pow
#print axioms lz78PhraseCount_ternary_three_pow

end Cslib.Algorithms.Lean.LZ78PhraseCountTests
