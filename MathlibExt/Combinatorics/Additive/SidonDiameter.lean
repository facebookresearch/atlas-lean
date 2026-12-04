/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Combinatorics.Additive.Sidon
import Mathlib.Tactic.LinearCombination

/-!
# A lower bound for the diameter of finite Sidon sets

Daniel Carter, Zach Hunter, and Kevin O'Bryant, *On the Diameter of Finite Sidon Sets*,
arXiv:2310.20032v1, Theorem 2.1.

Promoted from this repository's formalization in
`FormalizedPapers.Combinatorics.CarterHunterOBryant2023.SidonDiameter.LowerBound`.
-/

noncomputable section

namespace Finset

private theorem sub_eq_sub_cases {A : Finset ℤ} (hs : (A : Set ℤ).IsSidon)
    (a : ℤ) (ha : a ∈ A) (b : ℤ) (hb : b ∈ A) (c : ℤ) (hc : c ∈ A) (d : ℤ) (hd : d ∈ A)
    (h : a - b = c - d) : (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  have hs' : a + d = c + b := by linarith
  rcases hs a ha d hd c hc b hb hs' with ⟨hac, hdb⟩ | ⟨hab, _⟩
  · exact Or.inr ⟨hac, hdb.symm⟩
  · exact Or.inl ⟨hab, by linarith⟩

private def sidonHit (A : Finset ℤ) (i : ℤ) : ℝ := if i ∈ A then 1 else 0

private def sidonWindow (A : Finset ℤ) (T i : ℤ) : ℝ :=
  ((A.filter fun a => i - T ≤ a ∧ a < i).card : ℝ)

private def sidonLeft (A : Finset ℤ) (L j : ℤ) : ℝ :=
  ∑ a ∈ A, if a < L + j then 1 else 0

private def sidonRight (A : Finset ℤ) (R j : ℤ) : ℝ :=
  ∑ a ∈ A, if R + 1 - j ≤ a then 1 else 0

private def sidonEnds (A : Finset ℤ) (L R j : ℤ) : ℝ :=
  (sidonLeft A L j + sidonRight A R j) / 2

private lemma int_interval_card (a b : ℤ) (h : a ≤ b + 1) :
    ((Icc a b).card : ℝ) = (b : ℝ) - a + 1 := by
  rw [Int.card_Icc]
  have he : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  have he' : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast he
  rw [he']
  push_cast
  ring

private lemma int_interval_card_lower (a b : ℤ) :
    (b : ℝ) - a + 1 ≤ ((Icc a b).card : ℝ) := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ b + 1 - a
  · have he := int_interval_card a b (by omega)
    rw [Int.card_Icc] at he
    exact he.ge
  · have hh : (b : ℝ) - a + 1 ≤ 0 := by exact_mod_cast (show b - a + 1 ≤ 0 by omega)
    exact hh.trans (Nat.cast_nonneg _)

private lemma sidonWindow_shifts (A : Finset ℤ) (T i : ℤ) :
    sidonWindow A T i = ∑ t ∈ Icc 1 T, sidonHit A (i - t) := by
  unfold sidonWindow sidonHit
  rw [sum_boole]
  congr 1
  apply card_bij (fun a _ => i - a)
  · intro a ha
    simp only [mem_filter, mem_Icc] at ha ⊢
    exact ⟨⟨by omega, by omega⟩, by simpa using ha.1⟩
  · intro a ha b hb hab
    omega
  · intro t ht
    simp only [mem_filter, mem_Icc] at ht
    refine ⟨i - t, ?_, by omega⟩
    simp only [mem_filter]
    exact ⟨ht.2, by omega⟩

private lemma sidonHit_sum (A : Finset ℤ) (L R T t : ℤ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ R) (ht : t ∈ Icc 1 T) :
    (∑ i ∈ Icc (L + 1) (R + T), sidonHit A (i - t)) = A.card := by
  unfold sidonHit
  rw [sum_boole]
  congr 1
  apply card_bij (fun i _ => i - t)
  · intro i hi
    exact (mem_filter.mp hi).2
  · intro i hi j hj hij
    omega
  · intro a ha
    refine ⟨a + t, ?_, by omega⟩
    have ha' := hA a ha
    have ht' := mem_Icc.mp ht
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by simpa using ha⟩

private lemma sidonWindow_sum (A : Finset ℤ) (L R T : ℤ) (hT : 0 ≤ T)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ R) :
    (∑ i ∈ Icc (L + 1) (R + T), sidonWindow A T i) = A.card * (T : ℝ) := by
  simp_rw [sidonWindow_shifts]
  rw [sum_comm]
  have h := int_interval_card 1 T (by omega)
  rw [sum_congr rfl (fun t ht => sidonHit_sum A L R T t hA ht)]
  simp only [sum_const, nsmul_eq_mul]
  rw [h]
  ring

private lemma sidonHit_collision (A : Finset ℤ) (hs : (A : Set ℤ).IsSidon)
    (I : Finset ℤ) (t s : ℤ) (hts : t ≠ s) :
    (∑ i ∈ I, sidonHit A (i - t) * sidonHit A (i - s)) ≤ 1 := by
  have he : (∑ i ∈ I, sidonHit A (i - t) * sidonHit A (i - s)) =
      ((I.filter fun i => i - t ∈ A ∧ i - s ∈ A).card : ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro i hi
    unfold sidonHit
    by_cases ht : i - t ∈ A <;> by_cases hs' : i - s ∈ A <;> simp [ht, hs']
  rw [he]
  have hc : (I.filter fun i => i - t ∈ A ∧ i - s ∈ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_, hit, his⟩ := mem_filter.mp hi
    obtain ⟨_, hjt, hjs⟩ := mem_filter.mp hj
    rcases sub_eq_sub_cases hs (i - t) hit (i - s) his (j - t) hjt (j - s) hjs (by omega) with h | h
    · exact False.elim (hts (by omega))
    · omega
  exact_mod_cast hc

private lemma sidonWindow_sq_sum (A : Finset ℤ) (hs : (A : Set ℤ).IsSidon)
    (L R T : ℤ) (hT : 0 ≤ T) (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ R) :
    (∑ i ∈ Icc (L + 1) (R + T), sidonWindow A T i ^ 2) ≤
      (T : ℝ) ^ 2 + A.card * (T : ℝ) := by
  let I := Icc (L + 1) (R + T)
  let J := Icc 1 T
  have hJ : (J.card : ℝ) = T := by
    simpa [J] using int_interval_card 1 T (by omega)
  have he : (∑ i ∈ I, sidonWindow A T i ^ 2) =
      ∑ t ∈ J, ∑ s ∈ J, ∑ i ∈ I, sidonHit A (i - t) * sidonHit A (i - s) := by
    simp_rw [sidonWindow_shifts, pow_two, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    rw [sum_comm]
  change (∑ i ∈ I, sidonWindow A T i ^ 2) ≤ _
  rw [he]
  calc
    _ ≤ ∑ t ∈ J, ∑ s ∈ J, (1 + if s = t then (A.card : ℝ) else 0) := by
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro s hs'
      by_cases hst : s = t
      · subst s
        have hdiag : (∑ i ∈ I, sidonHit A (i - t) * sidonHit A (i - t)) = A.card := by
          convert sidonHit_sum A L R T t hA ht using 1
          apply sum_congr rfl
          intro i hi
          unfold sidonHit
          split_ifs <;> norm_num
        rw [hdiag, ite_eq_left rfl]
        linarith
      · simpa [hst] using sidonHit_collision A hs I t s (Ne.symm hst)
    _ = (T : ℝ) ^ 2 + A.card * (T : ℝ) := by
      simp only [sum_add_distrib]
      have hj (t : ℤ) (ht : t ∈ J) :
          (∑ s ∈ J, if s = t then (A.card : ℝ) else 0) = A.card := by simp [ht]
      rw [sum_congr rfl hj]
      simp only [sum_const, nsmul_eq_mul]
      rw [hJ]
      ring

private lemma sidon_variance_upper (A : Finset ℤ) (hs : (A : Set ℤ).IsSidon)
    (L R T : ℤ) (hLR : L ≤ R) (hT : 0 ≤ T)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ R) (m : ℝ) :
    (∑ i ∈ Icc (L + 1) (R + T), (sidonWindow A T i - m) ^ 2) ≤
      (T : ℝ) ^ 2 + A.card * T - 2 * m * A.card * T + m ^ 2 * (R - L + T) := by
  have h1 := sidonWindow_sum A L R T hT hA
  have h2 := sidonWindow_sq_sum A hs L R T hT hA
  have hcard := int_interval_card (L + 1) (R + T) (by omega)
  have he : (∑ i ∈ Icc (L + 1) (R + T), (sidonWindow A T i - m) ^ 2) =
      (∑ i ∈ Icc (L + 1) (R + T), sidonWindow A T i ^ 2) -
      2 * m * (∑ i ∈ Icc (L + 1) (R + T), sidonWindow A T i) +
      ((Icc (L + 1) (R + T)).card : ℝ) * m ^ 2 := by
    calc
      _ = ∑ i ∈ Icc (L + 1) (R + T),
          (sidonWindow A T i ^ 2 - 2 * m * sidonWindow A T i + m ^ 2) := by
        apply sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
        simp [mul_assoc]
  rw [he, h1, hcard]
  push_cast
  nlinarith

private lemma sidon_diameter_coarse (A : Finset ℤ) (hs : (A : Set ℤ).IsSidon)
    (L R : ℤ) (hLR : L ≤ R) (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ R) :
    (A.card : ℝ) ^ 2 - A.card ≤ 2 * ((R : ℝ) - L) + 1 := by
  have hcard : A.offDiag.card ≤ (Icc (L - R) (R - L)).card := by
    apply card_le_card_of_injOn (fun p : ℤ × ℤ => p.1 - p.2)
    · intro p hp
      obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
      have ha' := hA p.1 ha
      have hb' := hA p.2 hb
      change p.1 - p.2 ∈ Icc (L - R) (R - L)
      rw [mem_Icc]
      constructor <;> omega
    · intro p hp q hq hpq
      obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
      obtain ⟨hc, hd, hcd⟩ := mem_offDiag.mp hq
      rcases sub_eq_sub_cases hs p.1 ha p.2 hb q.1 hc q.2 hd hpq with h | h
      · exact False.elim (hab h.1)
      · exact Prod.ext h.1 h.2
  have hcast : (A.offDiag.card : ℝ) ≤ ((Icc (L - R) (R - L)).card : ℝ) := by exact_mod_cast hcard
  rw [int_interval_card (L - R) (R - L) (by omega)] at hcast
  rw [offDiag_card] at hcast
  have hn : (A.card : ℝ) ^ 2 - A.card = (A.card * A.card - A.card : ℕ) := by
    cases h : A.card with
    | zero => simp
    | succ n =>
      rw [Nat.cast_sub (by nlinarith : n + 1 ≤ (n + 1) * (n + 1))]
      push_cast
      ring
  rw [← hn] at hcast
  push_cast at hcast
  linarith

private lemma variance_tangent_bound (k x t d z a : ℝ) (hx : x ^ 2 = k)
    (ht0 : a * k * x ≤ t) (ht1 : t ≤ a * k * x + 1)
    (hz : z ≤ t ^ 2 + k * t - 2 * (a * x) * k * t + (a * x) ^ 2 * (d + t)) :
    z ≤ a ^ 2 * k * (d - k ^ 2 + t) + k * t + 1 := by
  have he : t ^ 2 + k * t - 2 * (a * x) * k * t + (a * x) ^ 2 * (d + t) =
      a ^ 2 * k * (d - k ^ 2 + t) + k * t + (t - a * k * x) ^ 2 := by
    linear_combination a ^ 2 * (d + t - k ^ 2) * hx
  have hh : (t - a * k * x) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht0) (show 0 ≤ 1 - (t - a * k * x) by linarith)]
  rw [he] at hz
  linarith

private lemma scaled_variance_bound (k d t e a : ℝ) (hk : 1 ≤ k) (ha : 0 < a)
    (h : a * k * e ≤ a * k * (d - k ^ 2 + t) + k * t + 1) :
    k ^ 2 - (1 + 1 / a) * t + e - 1 / a ≤ d := by
  have he : a * k * (k ^ 2 - (1 + 1 / a) * t + e - 1 / a - d) =
      (a * k * e - (a * k * (d - k ^ 2 + t) + k * t + 1)) + 1 - k := by
    field_simp
    ring
  have hh : a * k * (k ^ 2 - (1 + 1 / a) * t + e - 1 / a - d) ≤ 0 := by
    rw [he]
    linarith
  have hp : 0 < a * k := mul_pos ha (by linarith)
  by_contra hn
  have hh' := mul_pos hp (show 0 < k ^ 2 - (1 + 1 / a) * t + e - 1 / a - d by linarith)
  linarith

private def windowScale : ℝ := 107950 / 100000

private def windowRatio : ℝ := 86838 / 100000

private def lowerLevel : ℝ := 72720 / 100000

private def upperLevel : ℝ := 131609 / 100000

private def lowLoss : ℝ := (1 - lowerLevel) ^ 2

private def highLoss : ℝ := (upperLevel - 1) ^ 2

private def gapLoss : ℝ := (windowRatio - (upperLevel - lowerLevel)) ^ 2

private def startLoss : ℝ := (windowRatio - lowerLevel) ^ 2

private def firstCoefficient : ℝ := windowScale + 1 / windowScale - 2 * windowScale * highLoss

private def secondCoefficient : ℝ := windowRatio * windowScale + 1 / (windowRatio * windowScale) +
  2 * windowScale / windowRatio * gapLoss

private lemma first_finite_bound (k d t q u v : ℝ) (ht : t ≤ windowScale * q + 1)
    (h : k ^ 2 - (1 + 1 / windowScale ^ 2) * t +
      2 * ((u - 1) * lowLoss + (t - v) * highLoss) - 1 / windowScale ^ 2 ≤ d) :
    k ^ 2 - firstCoefficient * q + 2 * lowLoss * u - 2 * highLoss * v - 10 ≤ d := by
  norm_num [windowScale, lowLoss, highLoss, lowerLevel, upperLevel, firstCoefficient] at *
  linarith

private lemma second_finite_bound (k d t q u v : ℝ) (ht : t ≤ windowRatio * windowScale * q + 1)
    (h : k ^ 2 - (1 + 1 / (windowRatio * windowScale) ^ 2) * t +
      (2 / windowRatio ^ 2) * ((v - u - t) * gapLoss + (u - 1) * startLoss) -
      1 / (windowRatio * windowScale) ^ 2 ≤ d) :
    k ^ 2 - secondCoefficient * q + (2 / windowRatio ^ 2) * (startLoss - gapLoss) * u +
      (2 / windowRatio ^ 2) * gapLoss * v - 10 ≤ d := by
  norm_num [windowScale, windowRatio, gapLoss, startLoss, lowerLevel, upperLevel, secondCoefficient] at *
  linarith

private lemma combine_finite_bounds (k d q u v : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : k ^ 2 - firstCoefficient * q + 2 * lowLoss * u - 2 * highLoss * v - 10 ≤ d)
    (h2 : k ^ 2 - secondCoefficient * q + (2 / windowRatio ^ 2) * (startLoss - gapLoss) * u +
      (2 / windowRatio ^ 2) * gapLoss * v - 10 ≤ d) :
    k ^ 2 - (199058 / 100000 : ℝ) * q - 10 ≤ d := by
  have h := add_le_add
    (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 509031 / 1000000 by norm_num))
    (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 490969 / 1000000 by norm_num))
  norm_num [firstCoefficient, secondCoefficient, windowScale, windowRatio,
    lowLoss, highLoss, gapLoss, startLoss, lowerLevel, upperLevel] at h
  linarith

private lemma sidonLeft_nonneg (A : Finset ℤ) (L j : ℤ) : 0 ≤ sidonLeft A L j := by
  unfold sidonLeft
  apply sum_nonneg
  intro a ha
  split_ifs <;> norm_num

private lemma sidonRight_nonneg (A : Finset ℤ) (R j : ℤ) : 0 ≤ sidonRight A R j := by
  unfold sidonRight
  apply sum_nonneg
  intro a ha
  split_ifs <;> norm_num

private lemma sidonEnds_nonneg (A : Finset ℤ) (L R j : ℤ) : 0 ≤ sidonEnds A L R j := by
  exact div_nonneg (add_nonneg (sidonLeft_nonneg A L j) (sidonRight_nonneg A R j)) (by norm_num)

private lemma sidonEnds_mono (A : Finset ℤ) (L R : ℤ) : Monotone (sidonEnds A L R) := by
  intro i j hij
  unfold sidonEnds sidonLeft sidonRight
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add <;> apply sum_le_sum <;> intro a ha <;>
    split_ifs <;> norm_num <;> omega

private lemma sidonEnds_zero (A : Finset ℤ) (L R : ℤ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ R) : sidonEnds A L R 0 = 0 := by
  unfold sidonEnds sidonLeft sidonRight
  have hl : (∑ a ∈ A, if a < L + 0 then (1 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [ite_eq_right (by have h := hA a ha; omega)]
  have hr : (∑ a ∈ A, if R + 1 - 0 ≤ a then (1 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [ite_eq_right (by have h := hA a ha; omega)]
  rw [hl, hr]
  norm_num

private lemma sidonEnds_nonpos_index (A : Finset ℤ) (L R j : ℤ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ R) (hj : j ≤ 0) : sidonEnds A L R j = 0 := by
  apply le_antisymm _ (sidonEnds_nonneg A L R j)
  simpa [sidonEnds_zero A L R hA] using sidonEnds_mono A L R hj

private lemma sidonWindow_left_difference (A : Finset ℤ) (L T j : ℤ) (hT : 0 ≤ T) :
    sidonWindow A T (L + j) = sidonLeft A L j - sidonLeft A L (j - T) := by
  unfold sidonWindow sidonLeft
  rw [← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases h1 : a < L + j
  · by_cases h2 : a < L + (j - T)
    · simp [h1, h2]
      omega
    · simp [h1, h2, show L + j - T ≤ a ∧ a < L + j by omega]
  · simp [h1, show ¬ a < L + (j - T) by omega]

private lemma sidonWindow_right_difference (A : Finset ℤ) (R T j : ℤ) (hT : 0 ≤ T) :
    sidonWindow A T (R + T + 1 - j) = sidonRight A R j - sidonRight A R (j - T) := by
  unfold sidonWindow sidonRight
  rw [← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases h1 : R + 1 - j ≤ a
  · by_cases h2 : R + 1 - (j - T) ≤ a
    · simp only [h1, h2, ite_true, ite_false,
        show ¬ (R + T + 1 - j - T ≤ a ∧ a < R + T + 1 - j) by omega]
      norm_num
    · simp [h1, h2, show R + T + 1 - j - T ≤ a ∧ a < R + T + 1 - j by omega]
  · simp only [h1, ite_false, show ¬ R + 1 - (j - T) ≤ a by omega,
      show ¬ (R + T + 1 - j - T ≤ a ∧ a < R + T + 1 - j) by omega]
    norm_num

private lemma sidonWindow_ends_difference (A : Finset ℤ) (L R T j : ℤ) (hT : 0 ≤ T) :
    (sidonWindow A T (L + j) + sidonWindow A T (R + T + 1 - j)) / 2 =
      sidonEnds A L R j - sidonEnds A L R (j - T) := by
  rw [sidonWindow_left_difference A L T j hT, sidonWindow_right_difference A R T j hT]
  unfold sidonEnds
  ring

private lemma sidon_end_energy (A : Finset ℤ) (L R T H : ℤ) (hT : 0 ≤ T)
    (hsep : 2 * H ≤ R - L + T)
    (m : ℝ) :
    2 * (∑ j ∈ Icc 1 H, (sidonEnds A L R j - sidonEnds A L R (j - T) - m) ^ 2) ≤
      ∑ i ∈ Icc (L + 1) (R + T), (sidonWindow A T i - m) ^ 2 := by
  let I := Icc (L + 1) (R + T)
  let J := Icc 1 H
  let f : ℤ → ℝ := fun i => (sidonWindow A T i - m) ^ 2
  have hleft : J.image (fun j => L + j) ⊆ I := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have hj' := mem_Icc.mp hj
    apply mem_Icc.mpr
    constructor <;> omega
  have hright : J.image (fun j => R + T + 1 - j) ⊆ I := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have hj' := mem_Icc.mp hj
    apply mem_Icc.mpr
    constructor <;> omega
  have hdis : Disjoint (J.image (fun j => L + j)) (J.image (fun j => R + T + 1 - j)) := by
    apply disjoint_left.mpr
    intro i hl hr
    obtain ⟨j, hj, he⟩ := mem_image.mp hl
    obtain ⟨k, hk, he'⟩ := mem_image.mp hr
    have hj' := mem_Icc.mp hj
    have hk' := mem_Icc.mp hk
    omega
  have hs : (∑ j ∈ J, f (L + j)) + (∑ j ∈ J, f (R + T + 1 - j)) ≤ ∑ i ∈ I, f i := by
    have hl := sum_image (s := J) (f := f) (g := fun j : ℤ => L + j)
      (fun j hj k hk he => by dsimp at he; omega)
    have hr := sum_image (s := J) (f := f) (g := fun j : ℤ => R + T + 1 - j)
      (fun j hj k hk he => by dsimp at he; omega)
    rw [← hl, ← hr, ← sum_union hdis]
    apply sum_le_sum_of_subset_of_nonneg (union_subset hleft hright)
    intro i hi hn
    exact sq_nonneg _
  calc
    _ ≤ (∑ j ∈ J, f (L + j)) + (∑ j ∈ J, f (R + T + 1 - j)) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j hj
      rw [← sidonWindow_ends_difference A L R T j hT]
      dsimp [f]
      nlinarith [sq_nonneg (sidonWindow A T (L + j) - sidonWindow A T (R + T + 1 - j))]
    _ ≤ _ := hs

private lemma monotone_cutoff (f : ℤ → ℝ) (hf : Monotone f)
    (T : ℤ) (hT : 1 ≤ T) (a : ℝ) :
    ∃ u : ℤ, 1 ≤ u ∧ u ≤ T ∧
      (∀ j : ℤ, 1 ≤ j → j < u → f j < a) ∧
      (u < T → ∀ j : ℤ, u ≤ j → a ≤ f j) := by
  let S := (Icc 1 T).filter (fun j => a ≤ f j)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, ?_, ?_, ?_, ?_⟩
    · exact (mem_Icc.mp (mem_filter.mp (S.min'_mem hS)).1).1
    · exact (mem_Icc.mp (mem_filter.mp (S.min'_mem hS)).1).2
    · intro j hj hju
      by_contra hn
      have hjS : j ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hj, by
        have hh := (mem_Icc.mp (mem_filter.mp (S.min'_mem hS)).1).2
        omega⟩, le_of_not_gt hn⟩
      have hh := S.min'_le j hjS
      omega
    · intro hu j hj
      exact le_trans (mem_filter.mp (S.min'_mem hS)).2 (hf hj)
  · refine ⟨T, hT, le_rfl, ?_, ?_⟩
    · intro j hj hju
      by_contra hn
      apply hS
      exact ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj, hju.le⟩, le_of_not_gt hn⟩⟩
    · intro hu
      exact False.elim (lt_irrefl T hu)

private lemma two_disjoint_sums_le {f : ℤ → ℝ} {I J K : Finset ℤ}
    (hI : I ⊆ K) (hJ : J ⊆ K) (hd : Disjoint I J) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ I, f i) + (∑ i ∈ J, f i) ≤ ∑ i ∈ K, f i := by
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (union_subset hI hJ) (fun i hi hn => hf i)

private lemma first_cutoff_energy (f : ℤ → ℝ) (T u v : ℤ) (hu : 1 ≤ u) (huT : u ≤ T)
    (hv : 1 ≤ v) (hvT : v ≤ T) (huv : u ≤ v)
    (m a b : ℝ) (hm : 0 ≤ m) (ha : a < 1) (hb : 1 < b)
    (hlo : ∀ j : ℤ, 1 ≤ j → j < u → f j < a * m)
    (hhi : v < T → ∀ j : ℤ, v ≤ j → b * m ≤ f j) :
    ((u : ℝ) - 1) * (1 - a) ^ 2 * m ^ 2 + ((T : ℝ) - v) * (b - 1) ^ 2 * m ^ 2 ≤
      ∑ j ∈ Icc 1 T, (f j - m) ^ 2 := by
  have hs := two_disjoint_sums_le (f := fun j => (f j - m) ^ 2)
      (I := Icc 1 (u - 1)) (J := Icc (v + 1) T) (K := Icc 1 T)
      (fun j hj => by have h := mem_Icc.mp hj; apply mem_Icc.mpr; constructor <;> omega)
      (fun j hj => by have h := mem_Icc.mp hj; apply mem_Icc.mpr; constructor <;> omega)
      (by apply disjoint_left.mpr; intro j hj hj'; have h := mem_Icc.mp hj; have h' := mem_Icc.mp hj'; omega)
      (fun j => sq_nonneg _)
  have hl : ((u : ℝ) - 1) * (1 - a) ^ 2 * m ^ 2 ≤ ∑ j ∈ Icc 1 (u - 1), (f j - m) ^ 2 := by
    calc
      _ = ∑ j ∈ Icc 1 (u - 1), ((1 - a) * m) ^ 2 := by
        rw [sum_const, nsmul_eq_mul, int_interval_card 1 (u - 1) (by omega)]
        push_cast
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_Icc.mp hj
        have hh := hlo j hj'.1 (by omega)
        have hn : 0 ≤ (1 - a) * m := mul_nonneg (by linarith) hm
        nlinarith [sq_nonneg (f j - a * m)]
  have hh : ((T : ℝ) - v) * (b - 1) ^ 2 * m ^ 2 ≤ ∑ j ∈ Icc (v + 1) T, (f j - m) ^ 2 := by
    calc
      _ = ∑ j ∈ Icc (v + 1) T, ((b - 1) * m) ^ 2 := by
        rw [sum_const, nsmul_eq_mul, int_interval_card (v + 1) T (by omega)]
        push_cast
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_Icc.mp hj
        have hh := hhi (by omega) j (by omega)
        have hn : 0 ≤ (b - 1) * m := mul_nonneg (by linarith) hm
        nlinarith [sq_nonneg (f j - b * m)]
  linarith

private lemma second_cutoff_energy (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (T S u v : ℤ) (hS : 1 ≤ S) (hu : 1 ≤ u) (huT : u ≤ T)
    (hvT : v ≤ T)
    (m a b c : ℝ) (hm : 0 ≤ m) (ha : a ≤ c) (hb : b - a ≤ c)
    (hlo : ∀ j : ℤ, 1 ≤ j → j < u → f j < a * m)
    (hmid : ∀ j : ℤ, 1 ≤ j → j < v → f j < b * m)
    (hhi : u < T → ∀ j : ℤ, u ≤ j → a * m ≤ f j) :
    ((v : ℝ) - u - S) * (c - (b - a)) ^ 2 * m ^ 2 +
      ((u : ℝ) - 1) * (c - a) ^ 2 * m ^ 2 ≤
      ∑ j ∈ Icc 1 T, (f j - f (j - S) - c * m) ^ 2 := by
  have hs := two_disjoint_sums_le (f := fun j => (f j - f (j - S) - c * m) ^ 2)
      (I := Icc (u + S) (v - 1)) (J := Icc 1 (u - 1)) (K := Icc 1 T)
      (fun j hj => by have h := mem_Icc.mp hj; apply mem_Icc.mpr; constructor <;> omega)
      (fun j hj => by have h := mem_Icc.mp hj; apply mem_Icc.mpr; constructor <;> omega)
      (by apply disjoint_left.mpr; intro j hj hj'; have h := mem_Icc.mp hj; have h' := mem_Icc.mp hj'; omega)
      (fun j => sq_nonneg _)
  have hl : ((u : ℝ) - 1) * (c - a) ^ 2 * m ^ 2 ≤
      ∑ j ∈ Icc 1 (u - 1), (f j - f (j - S) - c * m) ^ 2 := by
    calc
      _ = ∑ j ∈ Icc 1 (u - 1), ((c - a) * m) ^ 2 := by
        rw [sum_const, nsmul_eq_mul, int_interval_card 1 (u - 1) (by omega)]
        push_cast
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_Icc.mp hj
        have hh := hlo j hj'.1 (by omega)
        have hn : 0 ≤ (c - a) * m := mul_nonneg (by linarith) hm
        have hle : (c - a) * m ≤ c * m - (f j - f (j - S)) := by linarith [hf (j - S)]
        nlinarith [sq_nonneg (c * m - (f j - f (j - S)) - (c - a) * m)]
  have hh : ((v : ℝ) - u - S) * (c - (b - a)) ^ 2 * m ^ 2 ≤
      ∑ j ∈ Icc (u + S) (v - 1), (f j - f (j - S) - c * m) ^ 2 := by
    calc
      _ ≤ ((Icc (u + S) (v - 1)).card : ℝ) * ((c - (b - a)) * m) ^ 2 := by
        have hc := int_interval_card_lower (u + S) (v - 1)
        push_cast at hc
        nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ((c - (b - a)) * m))]
      _ = ∑ j ∈ Icc (u + S) (v - 1), ((c - (b - a)) * m) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_Icc.mp hj
        have h1 := hmid j (by omega) (by omega)
        have h2 := hhi (by omega) (j - S) (by omega)
        have hn : 0 ≤ (c - (b - a)) * m := mul_nonneg (by linarith) hm
        have hle : (c - (b - a)) * m ≤ c * m - (f j - f (j - S)) := by linarith
        nlinarith [sq_nonneg (c * m - (f j - f (j - S)) - (c - (b - a)) * m)]
  linarith

private lemma large_card_separation (k x d t : ℝ) (hk : 100 ≤ k) (hx : 0 ≤ x)
    (hxk : x ^ 2 = k) (hd : k ^ 2 - k ≤ 2 * d + 1)
    (ht : t ≤ windowScale * k * x + 1) : 2 * t ≤ d := by
  have hx10 : 10 ≤ x := by nlinarith
  have hkx : 10 * x ≤ k := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx10)]
  have hkk : 10 * k * x ≤ k ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hkx)]
  have hkx10 : 10 * k ≤ k * x := by
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hx10)]
  norm_num [windowScale] at ht
  nlinarith

private lemma sidon_large_bound (A : Finset ℤ) (hs : (A : Set ℤ).IsSidon)
    (hcard : 100 ≤ A.card) (L R : ℤ) (hLR : L ≤ R)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ R) :
    (A.card : ℝ) ^ 2 - (199058 / 100000 : ℝ) * ((A.card : ℝ) * Real.sqrt A.card) - 10 ≤
      (R : ℝ) - L := by
  let k : ℝ := A.card
  let x : ℝ := Real.sqrt k
  let q : ℝ := k * x
  let T : ℤ := ⌈windowScale * q⌉
  let S : ℤ := ⌈windowRatio * windowScale * q⌉
  let m : ℝ := windowScale * x
  let f : ℤ → ℝ := sidonEnds A L R
  have hk : 100 ≤ k := by change (100 : ℝ) ≤ A.card; exact_mod_cast hcard
  have hx : 0 ≤ x := Real.sqrt_nonneg k
  have hxk : x ^ 2 = k := Real.sq_sqrt (by linarith)
  have hxpos : 0 < x := by nlinarith
  have hq : 0 < q := mul_pos (by linarith) hxpos
  have hτ : 0 < windowScale := by norm_num [windowScale]
  have hc : 0 < windowRatio := by norm_num [windowRatio]
  have hm : 0 < m := mul_pos hτ hxpos
  have hTlo : windowScale * q ≤ (T : ℝ) := Int.le_ceil _
  have hThi : (T : ℝ) ≤ windowScale * q + 1 := (Int.ceil_lt_add_one _).le
  have hSlo : windowRatio * windowScale * q ≤ (S : ℝ) := Int.le_ceil _
  have hShi : (S : ℝ) ≤ windowRatio * windowScale * q + 1 := (Int.ceil_lt_add_one _).le
  have hT : 1 ≤ T := Int.one_le_ceil_iff.mpr (mul_pos hτ hq)
  have hS : 1 ≤ S := Int.one_le_ceil_iff.mpr (mul_pos (mul_pos hc hτ) hq)
  have hd := sidon_diameter_coarse A hs L R hLR hA
  have hsepR := large_card_separation k x ((R : ℝ) - L) T hk hx hxk hd (by
    simpa [q, mul_assoc] using hThi)
  have hsep : 2 * T ≤ R - L := by exact_mod_cast hsepR
  have hf : Monotone f := sidonEnds_mono A L R
  have hfnonneg : ∀ j, 0 ≤ f j := sidonEnds_nonneg A L R
  obtain ⟨u, hu, huT, hulow, huhigh⟩ := monotone_cutoff f hf T hT (lowerLevel * m)
  obtain ⟨v, hv, hvT, hvlow, hvhigh⟩ := monotone_cutoff f hf T hT (upperLevel * m)
  have huv : u ≤ v := by
    by_contra hn
    have h1 := hulow v hv (by omega)
    have h2 := hvhigh (by omega) v le_rfl
    have hlv : lowerLevel < upperLevel := by norm_num [lowerLevel, upperLevel]
    nlinarith [mul_pos (sub_pos.mpr hlv) hm]
  have hfirst := first_cutoff_energy f T u v hu huT hv hvT huv m lowerLevel upperLevel
    hm.le (by norm_num [lowerLevel]) (by norm_num [upperLevel]) hulow hvhigh
  have hsecond := second_cutoff_energy f hfnonneg T S u v hS hu huT hvT
    m lowerLevel upperLevel windowRatio hm.le
    (by norm_num [lowerLevel, windowRatio])
    (by norm_num [upperLevel, lowerLevel, windowRatio]) hulow hvlow huhigh
  have henergyT := sidon_end_energy A L R T T (by omega) (by omega) m
  have hzero : ∀ j ∈ Icc 1 T, sidonEnds A L R (j - T) = 0 := by
    intro j hj
    exact sidonEnds_nonpos_index A L R (j - T) hA (by have hh := mem_Icc.mp hj; omega)
  have heq : (∑ j ∈ Icc 1 T, (sidonEnds A L R j - sidonEnds A L R (j - T) - m) ^ 2) =
      ∑ j ∈ Icc 1 T, (f j - m) ^ 2 := by
    apply sum_congr rfl
    intro j hj
    rw [hzero j hj, sub_zero]
  rw [heq] at henergyT
  have hvarT := sidon_variance_upper A hs L R T hLR (by omega) hA m
  have htangentT := variance_tangent_bound k x T ((R : ℝ) - L)
    (∑ i ∈ Icc (L + 1) (R + T), (sidonWindow A T i - m) ^ 2)
    windowScale hxk (by simpa [q, mul_assoc] using hTlo)
    (by simpa [q, mul_assoc] using hThi) (by simpa [m, k] using hvarT)
  have hTcombined : windowScale ^ 2 * k *
      (2 * (((u : ℝ) - 1) * lowLoss + ((T : ℝ) - v) * highLoss)) ≤
      windowScale ^ 2 * k * (((R : ℝ) - L) - k ^ 2 + T) + k * T + 1 := by
    have he : windowScale ^ 2 * k *
        (2 * (((u : ℝ) - 1) * lowLoss + ((T : ℝ) - v) * highLoss)) =
        2 * (((u : ℝ) - 1) * (1 - lowerLevel) ^ 2 * m ^ 2 +
          ((T : ℝ) - v) * (upperLevel - 1) ^ 2 * m ^ 2) := by
      dsimp [lowLoss, highLoss, m]
      rw [mul_pow, hxk]
      ring
    rw [he]
    linarith
  have hboundT := scaled_variance_bound k ((R : ℝ) - L) T
    (2 * (((u : ℝ) - 1) * lowLoss + ((T : ℝ) - v) * highLoss))
    (windowScale ^ 2) (by linarith) (sq_pos_of_pos hτ) hTcombined
  have hboundT' := first_finite_bound k ((R : ℝ) - L) T q u v hThi hboundT
  have henergyS := sidon_end_energy A L R S T (by omega) (by omega) (windowRatio * m)
  have hvarS := sidon_variance_upper A hs L R S hLR (by omega) hA (windowRatio * m)
  have htangentS := variance_tangent_bound k x S ((R : ℝ) - L)
    (∑ i ∈ Icc (L + 1) (R + S), (sidonWindow A S i - windowRatio * m) ^ 2)
    (windowRatio * windowScale) hxk (by simpa [q, mul_assoc] using hSlo)
    (by simpa [q, mul_assoc] using hShi) (by simpa [m, k, mul_assoc] using hvarS)
  have hScombined : (windowRatio * windowScale) ^ 2 * k *
      ((2 / windowRatio ^ 2) * (((v : ℝ) - u - S) * gapLoss + ((u : ℝ) - 1) * startLoss)) ≤
      (windowRatio * windowScale) ^ 2 * k * (((R : ℝ) - L) - k ^ 2 + S) + k * S + 1 := by
    have he : (windowRatio * windowScale) ^ 2 * k *
        ((2 / windowRatio ^ 2) * (((v : ℝ) - u - S) * gapLoss + ((u : ℝ) - 1) * startLoss)) =
        2 * (((v : ℝ) - u - S) * (windowRatio - (upperLevel - lowerLevel)) ^ 2 * m ^ 2 +
          ((u : ℝ) - 1) * (windowRatio - lowerLevel) ^ 2 * m ^ 2) := by
      dsimp [gapLoss, startLoss, m]
      rw [mul_pow windowScale x, hxk]
      field_simp
    rw [he]
    change 2 * (((v : ℝ) - u - S) * (windowRatio - (upperLevel - lowerLevel)) ^ 2 * m ^ 2 +
          ((u : ℝ) - 1) * (windowRatio - lowerLevel) ^ 2 * m ^ 2) ≤ _
    change 2 * (∑ j ∈ Icc 1 T, (f j - f (j - S) - windowRatio * m) ^ 2) ≤ _ at henergyS
    linarith
  have hboundS := scaled_variance_bound k ((R : ℝ) - L) S
    ((2 / windowRatio ^ 2) * (((v : ℝ) - u - S) * gapLoss + ((u : ℝ) - 1) * startLoss))
    ((windowRatio * windowScale) ^ 2) (by linarith) (sq_pos_of_pos (mul_pos hc hτ)) hScombined
  have hboundS' := second_finite_bound k ((R : ℝ) - L) S q u v hShi hboundS
  exact combine_finite_bounds k ((R : ℝ) - L) q u v hq.le
    (by exact_mod_cast (show 0 ≤ u by omega)) (by exact_mod_cast (show 0 ≤ v by omega))
    hboundT' hboundS'

end Finset

namespace Set.IsSidon

open Finset

/-- Carter–Hunter–O'Bryant's lower bound on the diameter of a nonempty finite Sidon set
of integers. For some uniform `C ≥ 0`, the diameter is at least
`k² - 1.99058 * k^(3/2) - C * k`, where `k` is the cardinality. -/
public theorem exists_card_sq_sub_le_max'_sub_min' :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset ℤ) (hA : A.Nonempty), (A : Set ℤ).IsSidon →
      (A.card : ℝ) ^ 2 - (199058 / 100000 : ℝ) * ((A.card : ℝ) * Real.sqrt A.card) -
        C * A.card ≤ ((A.max' hA - A.min' hA : ℤ) : ℝ) := by
  refine ⟨100, by norm_num, ?_⟩
  intro A hA hs
  have hLR := A.min'_le_max' hA
  have hbounds : ∀ a ∈ A, A.min' hA ≤ a ∧ a ≤ A.max' hA := by
    intro a ha
    exact ⟨A.min'_le a ha, A.le_max' a ha⟩
  rw [Int.cast_sub]
  by_cases hcard : 100 ≤ A.card
  · have h := sidon_large_bound A hs hcard (A.min' hA) (A.max' hA) hLR hbounds
    have hk : (100 : ℝ) ≤ A.card := by exact_mod_cast hcard
    linarith
  · have hk : (A.card : ℝ) ≤ 100 := by exact_mod_cast (show A.card ≤ 100 by omega)
    have hk0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ (A.max' hA : ℝ) - A.min' hA := by exact_mod_cast (sub_nonneg.mpr hLR)
    have hq : 0 ≤ (A.card : ℝ) * Real.sqrt A.card := mul_nonneg hk0 (Real.sqrt_nonneg _)
    nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hk)]

end Set.IsSidon
