/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem1051MainIrrationalityHolds

/-!
# Tests for the main irrationality statement of Erdős Problem 1051

`MathlibExt.NumberTheory.ErdosProblem1051Wanted.mainIrrationality_holds` is applied to the
sequences `2 ^ (2 ^ n)` and `2 ^ (3 ^ n)`, and to a sequence with a negative or zero initial
term followed by `2 ^ (2 ^ n)`.

Source: K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging
series: a problem of Erdős and Graham, arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442,
published as Bull. London Math. Soc. 58 (2026), e70457, doi:10.1112/blms.70457; T. Feng et al.,
Semi-Autonomous Mathematics Discovery with Gemini: a case study on the Erdős problems,
arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401; Erdős Problems #1051,
https://www.erdosproblems.com/1051.
-/

public section

namespace MathlibExtTest.NumberTheory.ErdosProblem1051MainIrrationalityHolds

open MathlibExt.NumberTheory.ErdosProblem1051Wanted

private def powerSequence (b n : ℕ) : ℤ := 2 ^ (b ^ n)

private lemma power_strictMono (b : ℕ) (hb : 1 < b) : StrictMono (powerSequence b) := by
  intro m n hmn
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) (pow_lt_pow_right₀ hb hmn)

private lemma power_growth (b : ℕ) (hb : 2 ≤ b) : GrowthCondition (powerSequence b) := by
  refine ⟨2, by norm_num, Filter.Eventually.of_forall ?_⟩
  intro n
  simp only [powerSequence, Int.cast_pow, Int.cast_ofNat]
  have he : (2 : ℕ) ^ n ≤ b ^ n := pow_le_pow_left₀ (by norm_num) hb n
  have hp : (2 : ℝ) ^ (2 ^ n : ℕ) ≤ (2 : ℝ) ^ (b ^ n) :=
    pow_le_pow_right₀ (by norm_num) he
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n : ℕ))
    hp (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n)
  have hroot : ((2 : ℝ) ^ (2 ^ n : ℕ)) ^ (1 / 2 ^ n : ℝ) = 2 := by
    simpa only [one_div, Nat.cast_pow, Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (n := 2 ^ n) (by norm_num) (by positivity))
  rwa [hroot] at h

example : Irrational (ErdosSeries (powerSequence 2)) :=
  mainIrrationality_holds _ (power_strictMono 2 (by norm_num))
    (power_growth 2 (by norm_num))

example : Irrational (ErdosSeries (powerSequence 3)) :=
  mainIrrationality_holds _ (power_strictMono 3 (by norm_num))
    (power_growth 3 (by norm_num))

private def prefixedSequence (z : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then z else powerSequence 2 n

private lemma prefixed_strictMono (z : ℤ) (hz : z ≤ 0) :
    StrictMono (prefixedSequence z) := by
  intro m n hmn
  have hn : n ≠ 0 := by omega
  by_cases hm : m = 0
  · subst m
    simp only [prefixedSequence, ite_eq_right hn]
    exact lt_of_le_of_lt hz (pow_pos (by norm_num) _)
  · simp only [prefixedSequence, ite_eq_right hm, ite_eq_right hn]
    exact power_strictMono 2 (by norm_num) hmn

private lemma prefixed_growth (z : ℤ) : GrowthCondition (prefixedSequence z) := by
  obtain ⟨c, hc, hg⟩ := power_growth 2 (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hg, Filter.eventually_ge_atTop 1] with n hn hn1
  simpa only [prefixedSequence, ite_eq_right (by omega : n ≠ 0)] using hn

example : Irrational (ErdosSeries (prefixedSequence (-1))) :=
  mainIrrationality_holds _ (prefixed_strictMono (-1) (by norm_num)) (prefixed_growth (-1))

example : Irrational (ErdosSeries (prefixedSequence 0)) :=
  mainIrrationality_holds _ (prefixed_strictMono 0 le_rfl) (prefixed_growth 0)

end MathlibExtTest.NumberTheory.ErdosProblem1051MainIrrationalityHolds
