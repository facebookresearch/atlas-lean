/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Tactic.Linarith

/-!
# Abel's inequality for integrals

Let `f` be nondecreasing on `[a, b]` and let `g` be integrable on `[a, b]` with nonnegative tail
integrals: `0 ≤ ∫ x in y..b, g x` for every `y ∈ [a, b]`. Then for every `L` with `L ≤ f x` on
`(a, b]`,

`L * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x`
(`le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg`).

Two choices of `L` give the usual forms:

* the **right-limit form** `f(a⁺) * ∫ g ≤ ∫ f g`, where `f(a⁺)` is the limit of `f` from the right
  at `a` (`le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_rightLim`), or with a specified
  right limit (`le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_of_tendsto`);
* the weaker **endpoint form** `f(a) * ∫ g ≤ ∫ f g`
  (`le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_left`).

For `a < b`, the right-limit form gives at least the endpoint bound because `f(a) ≤ f(a⁺)` and
`∫ g ≥ 0`. It can give a strictly better bound: let `f(a) = 0`, `f = 1` on `(a, b]` and `g = 1`.
Then the right-limit form is an equality while the endpoint form gives only `0 ≤ b - a`.
No sign condition on `f` is needed.

The proof applies the second mean value theorem of Mathlib
(`exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn`) to the nonnegative nondecreasing
function `max (f - L) 0`, which equals `f - L` on `(a, b]`.

## References

* Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous pricing",
  STOC 2019 (arXiv:1811.00763), Fact 4 (stated with `f(a⁺)`, for nonnegative `f`).
-/

@[expose] public section

open Set MeasureTheory Filter Topology

/-- **Abel's inequality for integrals.** Let `a ≤ b`. Suppose `f` is nondecreasing on `[a, b]`,
`g` is integrable there, and `∫ x in y..b, g x ≥ 0` for each `y ∈ [a, b]`. If `L ≤ f x` for each
`x ∈ (a, b]`, then `L * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x`. -/
theorem le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg {f g : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (htail : ∀ y ∈ Icc a b, 0 ≤ ∫ x in y..b, g x) (hL : ∀ x ∈ Ioc a b, L ≤ f x) :
    L * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x := by
  set h : ℝ → ℝ := fun x => max (f x - L) 0 with hh
  have hmono : MonotoneOn h (Icc a b) := fun x hx y hy hxy =>
    max_le_max (by linarith [hf hx hy hxy]) le_rfl
  obtain ⟨ξ, hξ, heq⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn (f := h) (g := g) hab
      (le_max_right _ _) hmono hg
  have hpos : 0 ≤ ∫ x in a..b, h x * g x := by
    rw [heq]
    exact mul_nonneg (le_max_right _ _) (htail ξ hξ)
  have hcongr : ∫ x in a..b, h x * g x = ∫ x in a..b, (f x - L) * g x := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le hab] at hx
    simp only [hh]
    rw [max_eq_left (sub_nonneg.2 (hL x hx))]
  have hfg : IntervalIntegrable (fun x => f x * g x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
    refine Integrable.bdd_mul (c := max |f a| |f b|) hg ?_ ?_
    · exact (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hf.mono Ioc_subset_Icc_self)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
      have h1 := hf (left_mem_Icc.2 hab) (Ioc_subset_Icc_self hx) hx.1.le
      have h2 := hf (Ioc_subset_Icc_self hx) (right_mem_Icc.2 hab) hx.2
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (f a), le_max_left |f a| |f b|]
      · linarith [le_abs_self (f b), le_max_right |f a| |f b|]
  have hsub : ∫ x in a..b, (f x - L) * g x =
      (∫ x in a..b, f x * g x) - L * ∫ x in a..b, g x := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub hfg (hg.const_mul L), intervalIntegral.integral_const_mul]
  rw [hcongr, hsub] at hpos
  linarith

/-- **Abel's inequality, endpoint form.** Let `a ≤ b`. Suppose `f` is nondecreasing on `[a, b]`,
`g` is integrable there, and `∫ x in y..b, g x ≥ 0` for every `y ∈ [a, b]`. Then
`f a * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x`. -/
theorem le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_left {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (htail : ∀ y ∈ Icc a b, 0 ≤ ∫ x in y..b, g x) :
    f a * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x :=
  le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg hab hf hg htail fun _ hx =>
    hf (left_mem_Icc.2 hab) (Ioc_subset_Icc_self hx) hx.1.le

/-- **Abel's inequality, right-limit form.** Let `a < b`, let `f` be nondecreasing on `[a, b]` with
limit `L` from the right at `a` (`f(a⁺) = L`), and let `g` be integrable on `[a, b]` with every tail
integral `∫ x in y..b, g x`, `y ∈ [a, b]`, nonnegative. Then
`L * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x`. -/
theorem le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_of_tendsto {f g : ℝ → ℝ}
    {a b L : ℝ} (hab : a < b) (hf : MonotoneOn f (Icc a b))
    (hlim : Tendsto f (𝓝[>] a) (𝓝 L)) (hg : IntervalIntegrable g volume a b)
    (htail : ∀ y ∈ Icc a b, 0 ≤ ∫ x in y..b, g x) :
    L * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x := by
  refine le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg hab.le hf hg htail fun x hx => ?_
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
  exact hf ⟨hy.1.le, hy.2.le.trans hx.2⟩ (Ioc_subset_Icc_self hx) hy.2.le

/-- **Abel's inequality at the right limit.** If `a < b`, `f` is nondecreasing on `[a, b]`,
`g` is integrable there and every tail integral `∫ x in y..b, g x` for `y ∈ [a, b]` is
nonnegative, then the integral of `f * g` is at least the right limit of `f` at `a` times
the integral of `g`. No separate limit hypothesis is needed. -/
theorem le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_rightLim {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : MonotoneOn f (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (htail : ∀ y ∈ Icc a b, 0 ≤ ∫ x in y..b, g x) :
    Function.rightLim f a * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x := by
  have hbdd : BddBelow (f '' Ioo a b) := by
    refine ⟨f a, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hf (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self hx) hx.1.le
  have hL := MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hab)
    (hf.mono Ioo_subset_Icc_self) hbdd
  exact le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_of_tendsto hab hf
    (tendsto_rightLim_of_tendsto ⟨_, hL⟩) hg htail
