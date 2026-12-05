/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/InformationTheory/RandomSamplingErrorBound.lean` (Axiomatic-AI/AxQM, branch
`independent`, commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portion is the statement of
`card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow` and its docstring, which AxQM
states, without proof, as `Finset.card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow`.
Changes made: AxQM's hypothesis `ε * n ≤ E.card - 2 * (s - 1)` is replaced by `s + ε * n ≤ t`, as
the docstring explains; the theorem is renamed into this file's namespace; its docstring now says
what `S`, `E`, `C` and `p` are and which hypotheses the bound needs, gives the exercise's own
thresholds and ends with a `Source:` paragraph; the proof is new. The attribution notices of AxQM's
NOTICE file that pertain to this statement are reproduced in `WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.Sampling.WithoutReplacement

/-!
# The random-sampling bound for the BB84 test

Fix a set `S` of `2 * n` bits, of which those in `E ⊆ S` are in error, and take a uniformly random
`n`-element subset `C ⊆ S` as check bits. Nielsen and Chuang's Exercise 12.27 concerns the
probability that the check bits show few errors while the other `n` bits `S \ C` hold many. For
natural numbers `s` and `t` and a real `ε ≥ 0` with `s + ε * n ≤ t`, fewer than `s` errors on `C`
and more than `t` errors on `S \ C` make the errors on `S \ C` outnumber those on `C` by more than
`ε * n`. Applied to the indicator of the correct bits, Hoeffding's bound for sampling without
replacement (`Finset.card_sample_tail_le`) shows that at most a proportion
`Real.exp (-(ε ^ 2 * n) / 2)` of the `n`-element subsets of `S` do this, which is at most the
bound `(2 * n + 1) * 2 ^ (-(ε ^ 2 * n) / 4)` that Axiomatic AI states for the exercise.

## Main results

* `card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow`: the random-sampling bound.
-/

@[expose] public section

namespace MathlibExt.Probability.Sampling.RandomSamplingErrorBound

open Finset

variable {α : Type*} [DecidableEq α]

-- The proof does not use `hs`; it is kept so that the statement stays the one its page states.
set_option linter.unusedVariables false in
/-- **Random-sampling error bound for the full BB84 test event** (Nielsen & Chuang, Exercise
12.27). The exponential bound `p ≤ (2 n + 1) * 2 ^ (-ε² n / 4)` holds for the full event of the
exercise — *fewer than `s` errors on the check bits `C`* **and** *more than `t` errors on the
untested rest `S \ C`*. The bits form a set `S` of `2 n` elements, `E ⊆ S` is the set of bits in
error, the check bits `C` form a uniformly random `n`-element subset of `S`, and `p`, the
probability of the event, is the number of `n`-element subsets `C ⊆ S` with it divided by
`(2 n).choose n`; the bound holds for all natural numbers `s ≥ 1` and `t` and every real `ε ≥ 0`
with `s + ε * n ≤ t`.

Here `(E \ C).card` counts errors on the untested bits `S \ C` (as `E ⊆ S`), which is the
exercise's count of more than `(δ + ε) n` errors among the remaining `n` bits.

Lean variant: the hypothesis `ε * n ≤ E.card - 2 * (s - 1)` of AxQM's statement, a lower bound on
the total number of errors, is replaced by the exercise's separation `s + ε * n ≤ t` between the
two thresholds (`δ n` and `(δ + ε) n`). AxQM's hypothesis excludes valid instances of the
exercise: with `t = s + ε * n` and `E.card = t + 1`, it forces `s ≤ 3`.

Nielsen and Chuang pose the exercise with these thresholds: fewer than `δ n` errors on the `n`
check bits and more than `(δ + ε) n` errors on the remaining `n` bits, that is, `s = δ n` and
`t = (δ + ε) n` when these are whole numbers.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, Exercise 12.27; stated by Axiomatic AI, with the hypothesis
`ε * n ≤ E.card - 2 * (s - 1)` and without proof, as
`Finset.card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow` in
`AxQM/ToMathlib/InformationTheory/RandomSamplingErrorBound.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167).
-/
theorem card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow
    {n : ℕ} (S E : Finset α)
    (s t : ℕ) (ε : ℝ) (hS : S.card = 2 * n) (hE : E ⊆ S) (hs : 1 ≤ s) (hε : 0 ≤ ε)
    (hst : (s : ℝ) + ε * n ≤ t) :
    (((S.powersetCard n).filter
        (fun C => (C ∩ E).card < s ∧ t < (E \ C).card)).card : ℝ) / ((2 * n).choose n)
      ≤ (2 * n + 1) * (2 : ℝ) ^ (-(ε ^ 2 * n) / 4) := by
  have hchoose : (0 : ℝ) < ((2 * n).choose n : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- For `n = 0` there is one candidate, `C = ∅`, and the right side is `1`.
    have hle : ((S.powersetCard 0).filter
        (fun C => (C ∩ E).card < s ∧ t < (E \ C).card)).card ≤ 1 :=
      (card_filter_le _ _).trans (by simp)
    simp only [mul_zero, Nat.choose_self, Nat.cast_one, div_one, Nat.cast_zero, neg_zero,
      zero_div, Real.rpow_zero, zero_add, mul_one]
    exact_mod_cast hle
  -- Weight `1` on the correct bits and `0` on the errors: the weight of a sample `C` is the
  -- number of correct bits in it, `n - (C ∩ E).card`, and its mean is `n - E.card / 2`.
  set c : α → ℝ := fun i => if i ∉ E then 1 else 0 with hc_def
  have hc : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1 := by
    intro i _
    by_cases h : i ∈ E <;> simp [c, h]
  have hsum (C : Finset α) : ∑ i ∈ C, c i = ((C \ E).card : ℝ) := by
    rw [hc_def, sum_boole, sdiff_eq_filter]
  have hSne : S.Nonempty := by
    rw [← card_pos, hS]
    omega
  -- The event makes the weight exceed its mean by more than `ε * n / 2`.
  have hsub : (S.powersetCard n).filter (fun C => (C ∩ E).card < s ∧ t < (E \ C).card) ⊆
      {C ∈ powersetCard n S |
        n * ((∑ i ∈ S, c i) / #S) + ε / 2 * n * 1 ≤ ∑ i ∈ C, c i} := by
    intro C hC
    rw [mem_filter, mem_powersetCard] at hC ⊢
    obtain ⟨⟨hCS, hCn⟩, hlt, hgt⟩ := hC
    refine ⟨⟨hCS, hCn⟩, ?_⟩
    have h1 := card_sdiff_add_card_inter C E
    have h2 := card_sdiff_add_card_inter E C
    have h3 := card_sdiff_add_card_eq_card hE
    rw [inter_comm E C] at h2
    rw [hCn] at h1
    rw [hS] at h3
    rw [hsum, hsum, hS]
    have hlt' : ((C ∩ E).card : ℝ) + 1 ≤ s := by exact_mod_cast hlt
    have hgt' : (t : ℝ) + 1 ≤ (E \ C).card := by exact_mod_cast hgt
    have h1' : ((C \ E).card : ℝ) + (C ∩ E).card = n := by exact_mod_cast h1
    have h2' : ((E \ C).card : ℝ) + (C ∩ E).card = E.card := by exact_mod_cast h2
    have h3' : ((S \ E).card : ℝ) + E.card = 2 * n := by exact_mod_cast h3
    have hmean : (n : ℝ) * (((S \ E).card : ℝ) / ((2 * n : ℕ) : ℝ)) =
        ((S \ E).card : ℝ) / 2 := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp
    rw [hmean]
    linarith
  -- Hoeffding's bound for sampling without replacement: the proportion is at most
  -- `exp (-(ε ^ 2 * n) / 2)`.
  have hcount : (((S.powersetCard n).filter
      (fun C => (C ∩ E).card < s ∧ t < (E \ C).card)).card : ℝ) ≤
        Real.exp (-(2 * n * (ε / 2) ^ 2)) * ((2 * n).choose n : ℕ) := by
    calc _ ≤ (#{C ∈ powersetCard n S |
            n * ((∑ i ∈ S, c i) / #S) + ε / 2 * n * 1 ≤ ∑ i ∈ C, c i} : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ _ := card_sample_tail_le S c (R := 1) one_pos hc hSne n (by positivity)
      _ = _ := by rw [hS]
  rw [div_le_iff₀ hchoose]
  refine hcount.trans (mul_le_mul_of_nonneg_right ?_ hchoose.le)
  -- Finally `exp (-(ε ^ 2 * n) / 2) ≤ 2 ^ (-(ε ^ 2 * n) / 4)`, as `log 2 < 2`, and
  -- `1 ≤ 2 * n + 1`.
  rw [Real.rpow_def_of_pos two_pos]
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos two_pos (by norm_num)
    linarith
  have hx : 0 ≤ ε ^ 2 * n := by positivity
  calc Real.exp (-(2 * n * (ε / 2) ^ 2))
      ≤ Real.exp (Real.log 2 * (-(ε ^ 2 * n) / 4)) := by
        rw [Real.exp_le_exp]
        nlinarith [Real.log_pos one_lt_two]
    _ ≤ (2 * n + 1) * Real.exp (Real.log 2 * (-(ε ^ 2 * n) / 4)) :=
        le_mul_of_one_le_left (Real.exp_pos _).le
          (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

end MathlibExt.Probability.Sampling.RandomSamplingErrorBound
