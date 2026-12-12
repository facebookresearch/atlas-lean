/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RelativePositionBinaryWordsFrequencyOfTendstoRelativePositionDiv
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Words.LetterPositionReconstruction
import MathlibExt.Combinatorics.Words.RelativePositionFrequency
import MathlibExt.Combinatorics.Words.RelativePositionReflection

/-!
# Tests for frequency from relative-position growth

The tests use words whose `b` positions are quadratic or arithmetic progressions, and the
letter-swapped reflections of these words (from `reflection_image_and_relativePosition`)
for the negative limits.
They exercise both infinite limits, zero, and positive and negative nonzero real limits.
-/

namespace MathlibExtTest.Combinatorics

namespace RelativePositionBinaryWordsFrequencyOfTendstoRelativePositionDiv

open Filter Topology MetaMathlibExt

private theorem periodic_exists (k : ℕ) (hk : 2 ≤ k) :
    ∃ w, BothLettersInfinite w ∧ w 0 = true ∧
      ∀ n, 1 ≤ n → letterPosition w false n = k * n - 1 := by
  apply (exists_word_letterPosition_eq_iff (fun n => k * n - 1)).2.mpr
  refine ⟨fun n hn => ?_, by omega,
    (Set.infinite_of_forall_exists_gt (s := Set.Ici (1 : ℕ))
      (fun n => ⟨n + 1, by simp, Nat.lt_succ_self n⟩)).mono ?_⟩
  · have hpos : 1 ≤ k * n := by nlinarith
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  · intro n hn
    change 1 ≤ n at hn
    have hpos : 1 ≤ k * n := by nlinarith
    refine ⟨hn, ?_⟩
    simp only [Nat.mul_add, Nat.mul_one]
    omega

private noncomputable def periodic (k : ℕ) (hk : 2 ≤ k) : ℕ → Bool :=
  Classical.choose (periodic_exists k hk)

private theorem periodic_spec (k : ℕ) (hk : 2 ≤ k) :
    BothLettersInfinite (periodic k hk) ∧
      ∀ n, 1 ≤ n → letterPosition (periodic k hk) false n = k * n - 1 :=
  ⟨(Classical.choose_spec (periodic_exists k hk)).1,
    (Classical.choose_spec (periodic_exists k hk)).2.2⟩

private theorem periodic_position_limit (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (letterPosition (periodic k hk) false n : ℝ) / n)
      atTop (𝓝 (k : ℝ)) := by
  have h := (tendsto_const_nhds (x := (k : ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [(periodic_spec k hk).2 n hn, Nat.cast_sub (by nlinarith : 1 ≤ k * n),
    Nat.cast_mul, Nat.cast_one, sub_div, mul_div_assoc,
    div_self (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), mul_one]

private theorem periodic_frequency (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ => (letterCount (periodic k hk) false m : ℝ) / m)
      atTop (𝓝 (1 / (k : ℝ))) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd₀ : 0 < 1 / (k : ℝ) := by positivity
  have hd₁ : 1 / (k : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  apply ((tendsto_letterCount_div_iff_tendsto_letterPosition_div (periodic_spec k hk).1 false).1
    (1 / (k : ℝ)) hd₀ hd₁.le).mpr
  simpa only [one_div, inv_inv] using periodic_position_limit k hk

example : Tendsto (fun m : ℕ => (letterCount (periodic 2 (by decide)) false m : ℝ) / m)
    atTop (𝓝 (1 / 2)) := by
  have hf := periodic_frequency 2 (by decide)
  have hr : Tendsto (fun n : ℕ =>
      (((relativePosition (periodic 2 (by decide)) n : ℝ) / n : ℝ) : EReal))
      atTop (𝓝 0) := by
    apply EReal.tendsto_coe.mpr
    convert tendsto_relativePosition_div_of_frequency (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hf using 1; norm_num
  exact (frequency_of_tendsto_relativePosition_div (periodic_spec 2 (by decide)).1 hr).2.2.1 rfl

example : Tendsto (fun m : ℕ => (letterCount (periodic 3 (by decide)) false m : ℝ) / m)
    atTop (𝓝 (1 / 3)) := by
  have hf := periodic_frequency 3 (by decide)
  have hr : Tendsto (fun n : ℕ =>
      (((relativePosition (periodic 3 (by decide)) n : ℝ) / n : ℝ) : EReal))
      atTop (𝓝 ((3 / 2 : ℝ) : EReal)) := by
    apply EReal.tendsto_coe.mpr
    convert tendsto_relativePosition_div_of_frequency (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1) hf using 1; norm_num
  have h := (frequency_of_tendsto_relativePosition_div (periodic_spec 3 (by decide)).1 hr).2.2.2
    (3 / 2) rfl (by norm_num)
  have hs : Real.sqrt (4 + (3 / 2 : ℝ) ^ 2) = 5 / 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hcalc : (2 + (3 / 2 : ℝ) - Real.sqrt (4 + (3 / 2 : ℝ) ^ 2)) /
      (2 * (3 / 2)) = 1 / 3 := by rw [hs]; norm_num
  simpa only [hcalc] using h

example : Tendsto (fun m : ℕ =>
    (letterCount (fun i => !(periodic 3 (by decide)) i) false m : ℝ) / m)
    atTop (𝓝 (2 / 3)) := by
  let w := periodic 3 (by decide)
  have hw : BothLettersInfinite (fun i => !w i) := by
    have hi : (fun i => !w i) ∈
        (fun v : ℕ → Bool => fun i => !v i) '' {v | BothLettersInfinite v ∧ v 0 = true} :=
      ⟨w, ⟨(Classical.choose_spec (periodic_exists 3 (by decide))).1,
        (Classical.choose_spec (periodic_exists 3 (by decide))).2.1⟩, rfl⟩
    rw [reflection_image_and_relativePosition.1] at hi
    exact hi.1
  have hrel := (reflection_image_and_relativePosition.2.2 w (fun i => !w i)
    (periodic_spec 3 (by decide)).1 hw).mp rfl
  have hr : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (3 / 2)) := by
    convert tendsto_relativePosition_div_of_frequency (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1) (periodic_frequency 3 (by decide)) using 1; norm_num
  have hr' : Tendsto (fun n : ℕ => (((relativePosition (fun i => !w i) n : ℝ) / n : ℝ) : EReal))
      atTop (𝓝 ((-3 / 2 : ℝ) : EReal)) := by
    apply EReal.tendsto_coe.mpr
    have hn : Tendsto (fun n : ℕ => -((relativePosition w n : ℝ) / n))
        atTop (𝓝 (-3 / 2)) := by simpa only [neg_div] using hr.neg
    apply hn.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hrel n hn, Int.cast_neg, neg_div, neg_neg]
  have hf := (frequency_of_tendsto_relativePosition_div hw hr').2.2.2
    (-3 / 2) rfl (by norm_num)
  have hs : Real.sqrt (4 + (-3 / 2 : ℝ) ^ 2) = 5 / 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hcalc : (2 + (-3 / 2 : ℝ) - Real.sqrt (4 + (-3 / 2 : ℝ) ^ 2)) /
      (2 * (-3 / 2)) = 2 / 3 := by rw [hs]; norm_num
  simpa only [hcalc] using hf

private theorem sparse_exists :
    ∃ w, BothLettersInfinite w ∧ w 0 = true ∧
      ∀ n, 1 ≤ n → letterPosition w false n = n ^ 2 := by
  apply (exists_word_letterPosition_eq_iff (fun n => n ^ 2)).2.mpr
  refine ⟨fun n hn => by nlinarith, by norm_num,
    (Set.infinite_of_forall_exists_gt (s := Set.Ici (1 : ℕ))
      (fun n => ⟨n + 1, by simp, Nat.lt_succ_self n⟩)).mono ?_⟩
  intro n hn
  change 1 ≤ n at hn
  refine ⟨hn, ?_⟩
  have hgap : n ^ 2 + 1 < (n + 1) ^ 2 := by nlinarith
  omega

private noncomputable def sparse : ℕ → Bool := Classical.choose sparse_exists

private theorem sparse_spec : BothLettersInfinite sparse ∧
    ∀ n, 1 ≤ n → letterPosition sparse false n = n ^ 2 :=
  ⟨(Classical.choose_spec sparse_exists).1, (Classical.choose_spec sparse_exists).2.2⟩

private theorem sparse_position_limit :
    Tendsto (fun n : ℕ => (letterPosition sparse false n : ℝ) / n) atTop atTop := by
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [sparse_spec.2 n hn, Nat.cast_pow, pow_two,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]

private theorem sparse_relative_limit :
    Tendsto (fun n : ℕ => (((relativePosition sparse n : ℝ) / n : ℝ) : EReal))
      atTop (𝓝 ⊤) := by
  have hb := (tendsto_letterCount_div_iff_tendsto_letterPosition_div sparse_spec.1 false).2.mpr
    sparse_position_limit
  have ha : Tendsto (fun m : ℕ => (letterCount sparse true m : ℝ) / m) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hb
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hs : (letterCount sparse true m : ℝ) + letterCount sparse false m = m := by
      exact_mod_cast letterCount_true_add_false sparse m
    rw [eq_sub_of_add_eq hs, sub_div, div_self (Nat.cast_ne_zero.mpr hm)]
  have hp := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div sparse_spec.1 true).1
    1 (by norm_num) (by norm_num)).mp ha
  apply EReal.tendsto_coe_nhds_top_iff.mpr
  apply tendsto_atTop_mono' atTop _
    (tendsto_atTop_add_const_right atTop (-2 : ℝ) sparse_position_limit)
  filter_upwards [hp.eventually_le_const (by norm_num : (1 / 1 : ℝ) < 2)] with n hn
  simp only [relativePosition_eq_sub, Int.cast_sub, Int.cast_natCast, sub_div]
  linarith

example : Tendsto (fun m : ℕ => (letterCount sparse false m : ℝ) / m) atTop (𝓝 0) :=
  (frequency_of_tendsto_relativePosition_div sparse_spec.1 sparse_relative_limit).1 rfl

private theorem reflected_sparse_infinite : BothLettersInfinite (fun i => !sparse i) := by
  have hi : (fun i => !sparse i) ∈
      (fun w : ℕ → Bool => fun i => !w i) '' {w | BothLettersInfinite w ∧ w 0 = true} :=
    ⟨sparse, ⟨(Classical.choose_spec sparse_exists).1,
      (Classical.choose_spec sparse_exists).2.1⟩, rfl⟩
  rw [reflection_image_and_relativePosition.1] at hi
  exact hi.1

example : Tendsto (fun m : ℕ => (letterCount (fun i => !sparse i) false m : ℝ) / m)
    atTop (𝓝 1) := by
  have hrel := (reflection_image_and_relativePosition.2.2 sparse (fun i => !sparse i)
    sparse_spec.1 reflected_sparse_infinite).mp rfl
  have hr : Tendsto (fun n : ℕ =>
      (((relativePosition (fun i => !sparse i) n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 ⊥) := by
    apply EReal.tendsto_coe_nhds_bot_iff.mpr
    apply ((tendsto_neg_atTop_atBot.comp
      (EReal.tendsto_coe_nhds_top_iff.mp sparse_relative_limit))).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change -((relativePosition sparse n : ℝ) / n) =
      (relativePosition (fun i => !sparse i) n : ℝ) / n
    rw [hrel n hn, Int.cast_neg, neg_div, neg_neg]
  exact (frequency_of_tendsto_relativePosition_div reflected_sparse_infinite hr).2.1 rfl

end RelativePositionBinaryWordsFrequencyOfTendstoRelativePositionDiv

end MathlibExtTest.Combinatorics
