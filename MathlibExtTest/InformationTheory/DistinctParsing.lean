/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DistinctParsing

/-!
# Tests: distinct parsings and the Lempel–Ziv correction term

The value of the correction term at `k = 2`, `n = 2 ^ 15` and at `k = 3`, `n = 3 ^ 8`, and
the convention `0` where `log_k n = 0`; positivity at `n = 2 ^ 15`; the empty word among
distinct words and every distinct binary word list of total length `2 ^ 15`; the limit and
eventual positivity at `k = 2`; and counterexamples for the alphabet-size, distinctness and
eventual-positivity hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.InformationTheory.DistinctParsing

open MathlibExt.InformationTheory.DistinctParsing Filter

/-- `log_2 2 ^ 15 = 15`. -/
theorem distinctParsing_logb_two_pow : Real.logb ((2 : ℕ) : ℝ) ((2 ^ 15 : ℕ) : ℝ) = 15 := by
  have hcast : ((2 ^ 15 : ℕ) : ℝ) = (2 : ℝ) ^ 15 := by norm_cast
  have hbase : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
  rw [hbase, hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- The correction term at `k = 2` and `n = 2 ^ 15`: `log_2 (2 n) = 16`, `log_2 16 = 4`, so
`ε = 2 (1 + 4) / 15 = 2 / 3`. -/
theorem distinctParsing_eps_two_pow : phraseCountEps 2 (2 ^ 15) = 2 / 3 := by
  have hcast : ((2 ^ 15 : ℕ) : ℝ) = (2 : ℝ) ^ 15 := by norm_cast
  have hbase : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
  have h16 : (2 : ℝ) * (2 : ℝ) ^ 15 = (2 : ℝ) ^ 16 := by ring
  have h4 : ((16 : ℕ) : ℝ) = (2 : ℝ) ^ 4 := by norm_num
  have hpow : ∀ n : ℕ, Real.logb (2 : ℝ) ((2 : ℝ) ^ n) = (n : ℝ) := fun n => by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  unfold phraseCountEps
  rw [hbase, hcast, h16, hpow, hpow, h4, hpow]
  norm_num

/-- With Mathlib's conventions the correction term is `0` where `log_k n = 0`: at `n = 0`,
at `n = 1`, and for the degenerate base `k = 1`. -/
theorem distinctParsing_eps_zero_of_logb_zero (k n : ℕ) :
    phraseCountEps k 0 = 0 ∧ phraseCountEps k 1 = 0 ∧ phraseCountEps 1 n = 0 := by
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
  refine ⟨?_, ?_, ?_⟩ <;> unfold phraseCountEps
  · rw [c0, h0, div_zero]
  · rw [c1, h1, div_zero]
  · rw [c1, hb, hb, div_zero]

/-- At `k = 2` and `n = 2 ^ 15`, `(1 - ε_n) log_2 n = 5 > 0`, so the positivity hypothesis of
the phrase-count bound is satisfiable. -/
theorem distinctParsing_pos_two_pow :
    (1 - phraseCountEps 2 (2 ^ 15)) * Real.logb ((2 : ℕ) : ℝ) ((2 ^ 15 : ℕ) : ℝ) = 5 := by
  rw [distinctParsing_eps_two_pow, distinctParsing_logb_two_pow]
  norm_num

/-- The distinct-parsing inequality allows the empty word among distinct words:
`2 · 3 ≤ 2 + 2 · 2 ^ 2` for `[], [0], [1]`. -/
theorem distinctParsing_nodup_empty_word :
    2 * [[], [false], [true]].length ≤ [[], [false], [true]].flatten.length +
      2 * Fintype.card Bool ^ 2 := by
  exact mul_length_le_of_nodup Fintype.card_bool.ge (by decide) 2

/-- Two letters are needed: over the one-letter alphabet `Unit`, the single word `()` has
`4 · 1 > 1 + 2 · 1 ^ 4`. -/
theorem distinctParsing_one_letter :
    ¬ 4 * [[()]].length ≤ [[()]].flatten.length + 2 * Fintype.card Unit ^ 4 := by
  rw [show [[()]].length = 1 from rfl, show [[()]].flatten.length = 1 from rfl,
    Fintype.card_unit]
  decide

/-- Distinct phrases are needed: `2 ^ 15` copies of the word `[true]` have total length
`2 ^ 15`, more than the `2 ^ 15 / 5` the bound allows. -/
theorem distinctParsing_repeated :
    ¬ ((List.replicate (2 ^ 15) [true]).length : ℝ) <
      (List.replicate (2 ^ 15) [true]).flatten.length /
        ((1 - phraseCountEps (Fintype.card Bool)
          (List.replicate (2 ^ 15) [true]).flatten.length) *
          Real.logb (Fintype.card Bool) (List.replicate (2 ^ 15) [true]).flatten.length) := by
  have hlen : (List.replicate (2 ^ 15) [true]).length = 2 ^ 15 := List.length_replicate
  have hflat : (List.replicate (2 ^ 15) [true]).flatten.length = 2 ^ 15 := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate]
    simp
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  rw [hlen, hflat, hcard, distinctParsing_pos_two_pow]
  norm_num

/-- Eventual positivity needs `2 ≤ k`: for `k = 1`, `log_1 n = 0` for every `n`. -/
theorem distinctParsing_base_one :
    ¬ ∀ᶠ n in atTop, 0 < (1 - phraseCountEps 1 n) * Real.logb 1 n := by
  have h0 : ∀ x : ℝ, Real.logb 1 x = 0 := fun x => by
    unfold Real.logb
    rw [Real.log_one, div_zero]
  intro hev
  obtain ⟨n, hn⟩ := hev.exists
  rw [h0] at hn
  simp at hn

/-- Eventual positivity at `k = 2`, the instance used with the bound on binary words. -/
theorem distinctParsing_eventually_two :
    ∀ᶠ n in atTop, 0 < (1 - phraseCountEps 2 n) * Real.logb 2 n := by
  have h := eventually_one_sub_phraseCountEps_mul_logb_pos (k := 2) le_rfl
  simpa using h

/-- The correction term tends to `0` for the binary alphabet. -/
theorem distinctParsing_tendsto_two :
    Tendsto (phraseCountEps 2) atTop (nhds 0) := by
  exact tendsto_phraseCountEps 2

/-- Every list of pairwise distinct binary words of total length `2 ^ 15` has at most `6553`
entries. -/
theorem distinctParsing_nodup_two_pow (ws : List (List Bool)) (hws : ws.Nodup)
    (hn : ws.flatten.length = 2 ^ 15) : ws.length ≤ 6553 := by
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  have hpos : 0 < (1 - phraseCountEps (Fintype.card Bool) ws.flatten.length) *
      Real.logb (Fintype.card Bool) ws.flatten.length := by
    rw [hcard, hn, distinctParsing_pos_two_pow]
    norm_num
  have h := length_lt_div_of_nodup hws hpos
  rw [hcard, hn, distinctParsing_pos_two_pow] at h
  have hlt : ws.length < 6554 := by
    have h' : (ws.length : ℝ) < 6554 := lt_of_lt_of_le h (by norm_num)
    exact_mod_cast h'
  omega

/-- The correction term at `k = 3` and `n = 3 ^ 8`: `log_3 (3 n) = 9`, `log_3 9 = 2`, so
`ε = 2 (1 + 2) / 8 = 3 / 4`. Together with the `k = 2` value this pins the base `k` of every
logarithm in `phraseCountEps`. -/
theorem distinctParsing_eps_three_pow : phraseCountEps 3 (3 ^ 8) = 3 / 4 := by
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
  simp only [phraseCountEps]
  rw [h9, h2, h8]
  norm_num

#print axioms mul_length_le_add_sum_of_cover
#print axioms mul_length_le_of_nodup
#print axioms tendsto_phraseCountEps
#print axioms eventually_one_sub_phraseCountEps_mul_logb_pos
#print axioms length_lt_div_of_forall_mul_le
#print axioms length_lt_div_of_nodup
#print axioms distinctParsing_logb_two_pow
#print axioms distinctParsing_eps_two_pow
#print axioms distinctParsing_eps_zero_of_logb_zero
#print axioms distinctParsing_pos_two_pow
#print axioms distinctParsing_nodup_empty_word
#print axioms distinctParsing_one_letter
#print axioms distinctParsing_repeated
#print axioms distinctParsing_base_one
#print axioms distinctParsing_eventually_two
#print axioms distinctParsing_tendsto_two
#print axioms distinctParsing_nodup_two_pow
#print axioms distinctParsing_eps_three_pow

end MathlibExtTest.InformationTheory.DistinctParsing
