/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! # Which means can a strictly positive continuous weight attain? -/

public section

open Set MeasureTheory

namespace intervalIntegral

variable {a b : ℝ}

private lemma balance_below {g : ℝ → ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hav : (∫ x in a..b, g x) ≤ 0) (hp : ∃ x ∈ Icc a b, 0 < g x) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < w x) ∧
      (∫ x in a..b, w x * g x) = 0 := by
  let k (x : ℝ) := max (g x) 0
  have hk : ContinuousOn k (Icc a b) := hg.sup continuousOn_const
  let J := ∫ x in a..b, k x * g x
  have hJ : 0 < J := by
    apply integral_pos hab (hk.mul hg)
    · intro x _; by_cases h : 0 ≤ g x
      · exact mul_nonneg (le_max_right _ _) h
      · simp [k, max_eq_right (le_of_not_ge h)]
    · obtain ⟨x, hx, h⟩ := hp
      exact ⟨x, hx, mul_pos (lt_max_of_lt_left h) h⟩
  let s := -(∫ x in a..b, g x) / J
  have hs : 0 ≤ s := div_nonneg (neg_nonneg.mpr hav) hJ.le
  refine ⟨fun x => 1 + s * k x, continuousOn_const.add (continuousOn_const.mul hk),
    fun x _ => by linarith [mul_nonneg hs (le_max_right (g x) 0 : 0 ≤ k x)], ?_⟩
  simp_rw [add_mul, one_mul, mul_assoc]
  have hi : IntervalIntegrable (fun x => k x * g x) volume a b :=
    (hk.mul hg).intervalIntegrable_of_Icc hab.le
  rw [integral_add (hg.intervalIntegrable_of_Icc hab.le) (hi.const_mul s),
    intervalIntegral.integral_const_mul]
  change (∫ x in a..b, g x) + s * J = 0
  dsimp only [s]; rw [div_mul_cancel₀ _ hJ.ne']; exact add_neg_cancel _

private lemma balance {g : ℝ → ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hn : ∃ x ∈ Icc a b, g x < 0) (hp : ∃ x ∈ Icc a b, 0 < g x) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < w x) ∧
      (∫ x in a..b, w x * g x) = 0 := by
  by_cases h : (∫ x in a..b, g x) ≤ 0
  · exact balance_below hab hg h hp
  · obtain ⟨w, hw, hwpos, hzero⟩ := balance_below (g := fun x => -g x) hab hg.neg
      (by rw [intervalIntegral.integral_neg]; linarith) (by simpa using hn)
    exact ⟨w, hw, hwpos, by
      simpa only [mul_neg, intervalIntegral.integral_neg, neg_eq_zero] using hzero⟩

private lemma centered_mean {f w : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (y : ℝ) :
    (∫ t in a..b, w t * (f t - y)) = (∫ t in a..b, w t * f t) - y * ∫ t in a..b, w t := by
  simp_rw [mul_sub]
  have hi : IntervalIntegrable (fun t => w t * f t) volume a b :=
    (hw.mul hf).intervalIntegrable_of_Icc hab.le
  rw [integral_sub hi ((hw.intervalIntegrable_of_Icc hab.le).mul_const y),
    intervalIntegral.integral_mul_const, mul_comm _ y]

/-- **Means attainable by strictly positive continuous densities on an interval.** Let $a<b$,
let $f:[a,b]\to\mathbb R$ be continuous, and fix a real number $y$. There is a continuous,
strictly positive weight $w$ on $[a,b]$ with $\int_a^b w=1$ and $\int_a^b wf=y$ exactly when
$f$ equals $y$ everywhere on the interval, or it takes values both below and above $y$ there.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.2,
Exercise 5.2.4, p. 197, asks for a point attaining the ordinary unweighted integral mean
of a continuous function. The range over all strictly positive continuous weights is derived here.
-/
theorem exists_positive_density_mean_iff {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (y : ℝ) :
    (∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < w x) ∧
      (∫ x in a..b, w x) = 1 ∧ (∫ x in a..b, w x * f x) = y) ↔
    (∀ x ∈ Icc a b, f x = y) ∨ ((∃ x ∈ Icc a b, f x < y) ∧ ∃ x ∈ Icc a b, y < f x) := by
  constructor
  · rintro ⟨w, hw, hp, h₁, h₂⟩
    have hzero := centered_mean hab hf hw y
    rw [h₁, h₂, mul_one, sub_self] at hzero
    by_cases hc : ∀ x ∈ Icc a b, f x = y
    · exact Or.inl hc
    push Not at hc
    obtain ⟨t, ht, hne⟩ := hc
    right; constructor
    · by_contra! h
      have hgt := sub_pos.mpr ((h t ht).lt_of_ne hne.symm)
      have hpos := integral_pos (f := fun x => w x * (f x - y)) hab
        (hw.mul (hf.sub continuousOn_const))
        (fun x hx => mul_nonneg (hp x (Ioc_subset_Icc_self hx)).le
          (sub_nonneg.mpr (h x (Ioc_subset_Icc_self hx)))) ⟨t, ht, mul_pos (hp t ht) hgt⟩
      linarith
    · by_contra! h
      have hlt := sub_neg.mpr ((h t ht).lt_of_ne hne)
      have hpos := integral_pos (f := fun x => -(w x * (f x - y))) hab
        (hw.mul (hf.sub continuousOn_const)).neg
        (fun x hx => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (hp x (Ioc_subset_Icc_self hx)).le (sub_nonpos.mpr (h x (Ioc_subset_Icc_self hx)))))
        ⟨t, ht, neg_pos.mpr (mul_neg_of_pos_of_neg (hp t ht) hlt)⟩
      rw [intervalIntegral.integral_neg, hzero, neg_zero] at hpos
      exact lt_irrefl _ hpos
  · intro h
    have hwitness : ∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < w t) ∧
        (∫ t in a..b, w t * (f t - y)) = 0 := by
      rcases h with hc | ⟨hl, hu⟩
      · refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, ?_⟩
        convert integral_congr (f := fun t => (1 : ℝ) * (f t - y)) (g := fun _ => 0)
          (a := a) (b := b) (μ := volume)
          (fun t ht => by simp [hc t (uIcc_of_le hab.le ▸ ht)]) using 1
        simp
      · exact balance (g := fun x => f x - y) hab (hf.sub continuousOn_const)
          (by simpa only [sub_neg] using hl) (by simpa only [sub_pos] using hu)
    obtain ⟨w, hw, hp, hzero⟩ := hwitness
    let M := ∫ t in a..b, w t
    have hM : 0 < M := integral_pos hab hw (fun t ht => (hp t (Ioc_subset_Icc_self ht)).le)
      ⟨a, left_mem_Icc.mpr hab.le, hp a (left_mem_Icc.mpr hab.le)⟩
    refine ⟨fun t => w t / M, hw.div_const M, fun t ht => div_pos (hp t ht) hM, ?_, ?_⟩
    · rw [intervalIntegral.integral_div]; exact div_self hM.ne'
    · have hm : (∫ t in a..b, w t * f t) = y * M :=
        sub_eq_zero.mp ((centered_mean hab hf hw y).symm.trans hzero)
      simp_rw [div_mul_eq_mul_div]
      rw [intervalIntegral.integral_div, hm, mul_div_cancel_right₀ _ hM.ne']

end intervalIntegral
