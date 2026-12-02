/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Combinatorics.Enumerative.CeilCotSingleton

open Real

-- At the first admissible index the three ceilings are 0, 1, and 2.
example : {n : ℕ | 1 ≤ n ∧ ⌈cot (π / (2 * n))⌉ = 1} = {2} := by
  apply (MetaMathlibExt.ceil_cot_singleton_iff 1 2 (by decide) (by decide)).2
  norm_num [cot_eq_cos_div_sin, sin_pi_div_two, cos_pi_div_two, sin_pi_div_four,
    cos_pi_div_four, sin_pi_div_six, cos_pi_div_six, Int.ceil_eq_iff]
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

-- The fiber of 4 is not the singleton {5}: the next ceiling is already at most 4.
example : {n : ℕ | 1 ≤ n ∧ ⌈cot (π / (2 * n))⌉ = 4} ≠ {5} := by
  intro h
  have hnext := ((MetaMathlibExt.ceil_cot_singleton_iff 4 5 (by decide) (by decide)).1 h).2.2
  norm_num at hnext
  have ht : 1 / 4 < tan (π / 12) :=
    lt_trans (by linarith [pi_gt_three]) (lt_tan (by positivity) (by linarith [pi_pos]))
  have hc : cot (π / 12) ≤ 4 := by
    rw [← tan_inv_eq_cot, inv_eq_one_div, div_le_iff₀ (by linarith : 0 < tan (π / 12))]
    linarith
  have : ⌈cot (π / 12)⌉ ≤ 4 := Int.ceil_le.mpr (by simpa using hc)
  omega

local notation "angle" => (fun m : ℕ => π / (2 * (m : ℝ)))
local notation "g" => (fun m : ℕ => ⌈cot (angle m)⌉)

private theorem first_ceilings : g 1 = 0 ∧ g 2 = 1 ∧ g 3 = 2 := by
  norm_num [cot_eq_cos_div_sin, cos_pi_div_two, sin_pi_div_four, cos_pi_div_four,
    sin_pi_div_six, cos_pi_div_six, Int.ceil_eq_iff]
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

private theorem cot_angle_range {m : ℕ} (hm : 2 ≤ m) : 0 < angle m ∧ angle m < π / 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [pi_pos]

-- Compare cotangents independently by taking reciprocals of positive tangents.
private theorem cot_ceil_mono_from_two : MonotoneOn g (Set.Ici 2) := by
  intro a ha b hb hab
  have ha' := cot_angle_range ha
  have hb' := cot_angle_range hb
  have hang : angle b ≤ angle a := by
    apply div_le_div_of_nonneg_left pi_pos.le
    · have ha₂ : 2 ≤ a := ha
      have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      positivity
    · gcongr
  have htan := strictMonoOn_tan.monotoneOn
    ⟨by linarith [hb'.1, pi_pos], hb'.2⟩ ⟨by linarith [ha'.1, pi_pos], ha'.2⟩ hang
  apply Int.ceil_mono
  rw [← tan_inv_eq_cot, ← tan_inv_eq_cot, inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (hb'.1.trans (lt_tan hb'.1 hb'.2)) htan

private theorem cot_lt_one_div {t : ℝ} (ht : 0 < t) (htπ : t < π / 2) :
    cot t < 1 / t := by
  rw [← tan_inv_eq_cot, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt ht (lt_tan ht htπ)

private theorem lt_cot_of_bound {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) (htπ : t < π)
    (h : k * t < 1 - t ^ 2 / 2) : k < cot t := by
  rw [cot_eq_cos_div_sin, lt_div_iff₀ (sin_pos_of_pos_of_lt_pi ht htπ)]
  exact (mul_le_mul_of_nonneg_left (sin_le ht.le) hk).trans_lt
    (h.trans_le one_sub_sq_div_two_le_cos)

private theorem ceiling_four {t : ℝ} (hlo : π / 12 ≤ t) (hhi : t ≤ π / 10) : ⌈cot t⌉ = 4 := by
  have ht : 0 < t := by linarith [pi_pos]
  have htπ : t < π / 2 := by linarith [pi_pos]
  have ht' : t ≤ 63 / 200 := by linarith [pi_lt_d2]
  have hsq : t ^ 2 ≤ (63 / 200 : ℝ) ^ 2 := by gcongr
  apply Int.ceil_eq_iff.mpr
  norm_num
  refine ⟨lt_cot_of_bound (by norm_num) ht (by linarith [pi_pos]) (by linarith), ?_⟩
  exact (cot_lt_one_div ht htπ).le.trans ((div_le_iff₀ ht).mpr (by linarith [pi_gt_three]))

private theorem fourth_through_seventh : g 4 ≤ 3 ∧ g 5 = 4 ∧ g 6 = 4 ∧ 4 < g 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Int.ceil_le.mpr
    norm_num
    have ht : 0 < π / 8 := by positivity
    exact (cot_lt_one_div ht (by linarith [pi_pos])).le.trans
      ((div_le_iff₀ ht).mpr (by linarith [pi_gt_three]))
  · norm_num
    exact ceiling_four (by linarith [pi_pos]) le_rfl
  · norm_num
    exact ceiling_four le_rfl (by linarith [pi_pos])
  · apply Int.lt_ceil.mpr
    norm_num
    have ht : 0 < π / 14 := by positivity
    have ht' : π / 14 ≤ 9 / 40 := by linarith [pi_lt_d2]
    have hsq : (π / 14) ^ 2 ≤ (9 / 40 : ℝ) ^ 2 := by gcongr
    exact lt_cot_of_bound (by norm_num) ht (by linarith [pi_pos]) (by linarith)

-- Both types of consecutive step, computed from the cotangent values rather than the theorem.
example : g 1 ≤ g 2 ∧ g 2 - g 1 = 1 ∧ g 5 ≤ g 6 ∧ g 6 - g 5 = 0 := by
  rw [first_ceilings.1, first_ceilings.2.1,
    fourth_through_seventh.2.1, fourth_through_seventh.2.2.1]
  decide

-- The set of occurrences of 1 is exactly {2}.
private theorem ncard_first_fiber : {m : ℕ | 1 ≤ m ∧ g m = 1}.ncard = 1 := by
  have h : {m : ℕ | 1 ≤ m ∧ g m = 1} = {2} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, heq⟩
      by_contra! hne
      rcases eq_or_lt_of_le hm with rfl | hm
      · linarith [first_ceilings.1]
      · have hmono := cot_ceil_mono_from_two (show 3 ∈ Set.Ici (2 : ℕ) by decide)
          (show m ∈ Set.Ici (2 : ℕ) from hm) (show 3 ≤ m by omega)
        linarith [first_ceilings.2.2]
    · rintro rfl
      exact ⟨by decide, first_ceilings.2.1⟩
  simp [h]

-- The set of occurrences of 4 is exactly {5, 6}.
example : {m : ℕ | 1 ≤ m ∧ g m = 4}.ncard = 2 := by
  obtain ⟨h₄, h₅, h₆, h₇⟩ := fourth_through_seventh
  have h : {m : ℕ | 1 ≤ m ∧ g m = 4} = {5, 6} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, heq⟩
      rcases eq_or_lt_of_le hm with rfl | hm
      · linarith [first_ceilings.1]
      rcases le_or_gt m 4 with hlo | hlo
      · have := cot_ceil_mono_from_two (show m ∈ Set.Ici (2 : ℕ) from hm)
          (show 4 ∈ Set.Ici (2 : ℕ) by decide) hlo
        linarith
      · by_contra! hne
        have := cot_ceil_mono_from_two (show 7 ∈ Set.Ici (2 : ℕ) by decide)
          (show m ∈ Set.Ici (2 : ℕ) from hm) (show 7 ≤ m by omega)
        linarith
    · rintro (rfl | rfl)
      · exact ⟨by decide, h₅⟩
      · exact ⟨by decide, h₆⟩
  rw [h, Set.ncard_pair (by decide)]

example : {m : ℕ | 1 ≤ m ∧ g m = 4}.ncard ∈ ({1, 2} : Set ℕ) :=
  MetaMathlibExt.ceil_cot_pi_div_two_mul_steps.2.2 4 (by decide)

-- Compute the two counts for r = 1 without the counting theorem.
example : {m : ℕ | 2 ≤ m ∧ g m ≤ 1}.ncard = 1 ∧
    2 * 1 - ((Finset.Icc 1 (1 : ℕ)).filter fun j : ℕ => {m : ℕ | 1 ≤ m ∧ g m = (j : ℤ)}.ncard = 1).card = 1 := by
  constructor
  · have hfiber : {m : ℕ | 2 ≤ m ∧ g m ≤ 1} = {2} := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hm, hgm⟩
        by_contra! hne
        have hmono := cot_ceil_mono_from_two (show 3 ∈ Set.Ici (2 : ℕ) by decide)
          (show m ∈ Set.Ici (2 : ℕ) from hm) (show 3 ≤ m by omega)
        linarith [first_ceilings.2.2]
      · rintro rfl
        exact ⟨le_rfl, first_ceilings.2.1.le⟩
    rw [hfiber, Set.ncard_singleton]
  · rw [Finset.Icc_self, Finset.filter_singleton, Nat.cast_one, ite_eq_left ncard_first_fiber]
    decide

example : {m : ℕ | 2 ≤ m ∧ g m ≤ 1}.ncard =
    2 * 1 - ((Finset.Icc 1 (1 : ℕ)).filter fun j : ℕ => {m : ℕ | 1 ≤ m ∧ g m = (j : ℤ)}.ncard = 1).card :=
  MetaMathlibExt.ncard_ceil_cot_le_eq_two_mul_sub_singletons 1 le_rfl

local notation "f" => (fun m : ℤ => ⌊cot (π / (2 * (m : ℝ)))⌋)
local notation "A" =>
  (fun k : ℕ => 1 ≤ k ∧ ∃! m : ℕ, 2 ≤ m ∧ -(k : ℤ) = f (-(m : ℤ)))
local notation "B" =>
  (fun k : ℕ => 2 ≤ k ∧ f (-(k : ℤ) - 1) < f (-(k : ℤ)) ∧ f (-(k : ℤ)) < f (-(k : ℤ) + 1))

-- The first singleton and its location are 1 and 2, independently of the counting identity.
example : Nat.nth A 0 = 1 ∧ Nat.nth B 0 = 2 := by
  have hneg (m : ℕ) : f (-(m : ℤ)) = -g m := by
    simp only [Int.cast_neg, Int.cast_natCast, mul_neg, div_neg, ← tan_inv_eq_cot, tan_neg,
      inv_neg, Int.floor_neg]
  obtain ⟨h₁, h₂, h₃⟩ := first_ceilings
  have hfiber := (MetaMathlibExt.ceil_cot_singleton_iff 1 2 le_rfl le_rfl).mpr
    ⟨show g 1 = (1 : ℤ) - 1 from h₁, h₂, show g 3 = (1 : ℤ) + 1 from h₃⟩
  have hu := (Set.eq_singleton_iff_unique_mem.mp hfiber).2
  have ha : A 1 := ⟨le_rfl, 2, ⟨le_rfl, by rw [hneg, h₂]; norm_num⟩, fun m hm =>
    hu m ⟨by omega, by simpa only [hneg, neg_inj] using hm.2.symm⟩⟩
  have hb : B 2 := by
    refine ⟨le_rfl, ?_⟩
    change f (-(↑(3 : ℕ) : ℤ)) < f (-(↑(2 : ℕ) : ℤ)) ∧
      f (-(↑(2 : ℕ) : ℤ)) < f (-(↑(1 : ℕ) : ℤ))
    rw [hneg 3, hneg 2, hneg 1, h₁, h₂, h₃]
    decide
  have hleastA : IsLeast (Set.ofPred A) 1 := ⟨ha, fun _ hx => hx.1⟩
  have hleastB : IsLeast (Set.ofPred B) 2 := ⟨hb, fun _ hx => hx.1⟩
  simp only [Nat.nth_zero, hleastA.csInf_eq, hleastB.csInf_eq, and_self]

example : 2 * Nat.nth A 0 = Nat.nth B 0 := by
  simpa only [Nat.sub_self, Nat.add_sub_cancel] using
    MetaMathlibExt.jeffery_floor_cot_singletons 1 le_rfl
