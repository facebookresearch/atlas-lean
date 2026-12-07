/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Indefinite integrals on an interval

Two facts about the indefinite integrals `x ↦ ∫ₐˣ g` of functions integrable on `[a, b]`.

* Fubini's theorem on a triangle, or integration by parts for indefinite integrals:
  `∫ₐᵇ f(x) (∫ₐˣ g(y) dy) dx = ∫ₐᵇ g(y) (∫ᵧᵇ f(x) dx) dy`, as both sides integrate `f(x) g(y)`
  over the triangle `a < y < x ≤ b` (`integral_mul_integral_swap`).
* A function whose indefinite integral is affine, `x ↦ c + m x`, on `[a, b]` equals `m` almost
  everywhere on `[a, b]` (`ae_eq_of_integral_eq_affine`), by Lebesgue's differentiation theorem;
  this is the almost-everywhere form, for integrable functions, of
  `MathlibExt.eqOn_Icc_of_integral_eq_affine` for continuous ones.

## Main results

* `integral_mul_integral_swap`: Fubini's theorem on the triangle below the diagonal.
* `ae_eq_of_integral_eq_affine`: an affine indefinite integral forces a constant integrand.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace MathlibExt.MeasureTheory.IndefiniteIntegral

/-- **Fubini's theorem on a triangle.** For `a ≤ b` and `f`, `g` integrable on `[a, b]`,
`∫ₐᵇ f(x) (∫ₐˣ g(y) dy) dx = ∫ₐᵇ g(y) (∫ᵧᵇ f(x) dx) dy`.

Source: derived here, from Fubini's theorem. -/
theorem integral_mul_integral_swap {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, f x * ∫ y in a..x, g y = ∫ y in a..b, g y * ∫ x in y..b, f x := by
  set μ := volume.restrict (Ioc a b)
  have hf' : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf
  have hg' : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg
  set T : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hT : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst
  set F : ℝ × ℝ → ℝ := T.indicator fun p => f p.1 * g p.2
  have hF : Integrable F (μ.prod μ) := (hf'.mul_prod hg').indicator hT
  have hL : ∀ x ∈ Ioc a b, f x * (∫ y in a..x, g y) = ∫ y, F (x, y) ∂μ := by
    intro x hx
    have h1 : (∫ y in a..x, g y) = ∫ y in Ioc a b ∩ Iio x, g y := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        show Ioc a b ∩ Iio x = Ioo a x by
          ext y; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans hx.2⟩, h2⟩]
    rw [h1, ← setIntegral_indicator measurableSet_Iio, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y < x
    · simp [F, T, hy]
    · simp [F, T, hy]
  have hR : ∀ y ∈ Ioc a b, g y * (∫ x in y..b, f x) = ∫ x, F (x, y) ∂μ := by
    intro y hy
    have h1 : (∫ x in y..b, f x) = ∫ x in Ioc a b ∩ Ioi y, f x := by
      rw [intervalIntegral.integral_of_le hy.2,
        show Ioc a b ∩ Ioi y = Ioc y b by
          ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
          constructor
          · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨hy.1.trans h1, h2⟩, h1⟩]
    rw [h1, ← setIntegral_indicator measurableSet_Ioi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hxy : y < x
    · simp [F, T, hxy, mul_comm]
    · simp [F, T, hxy]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    setIntegral_congr_fun measurableSet_Ioc hL, setIntegral_congr_fun measurableSet_Ioc hR]
  exact integral_integral_swap hF

/-- **An integrable function with an affine indefinite integral is constant almost
everywhere.** If `g` is integrable on `[a, b]` and `∫ₐˣ g = c + m x` for every `x ∈ [a, b]`, then
`g = m` almost everywhere on `[a, b]`.

Source: derived here, from Lebesgue's differentiation theorem. -/
theorem ae_eq_of_integral_eq_affine {g : ℝ → ℝ} {a b c m : ℝ} (hg : IntegrableOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, ∫ t in a..x, g t = c + m * x) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), g x = m := by
  have hG : Integrable ((Icc a b).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hg
  have hderiv := LocallyIntegrable.ae_hasDerivAt_integral hG.locallyIntegrable
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hderiv] with x hx hxI
  have hext : ∀ y ∈ Icc a b, ∫ t in a..y, (Icc a b).indicator g t = ∫ t in a..y, g t :=
    fun y hy => intervalIntegral.integral_congr fun t ht => by
      have : t ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.2 (hy.1.trans hy.2)) hy ht
      simp only [indicator_of_mem this]
  have h2 : HasDerivAt (fun y => ∫ t in a..y, (Icc a b).indicator g t) m x := by
    have hlin : HasDerivAt (fun y : ℝ => c + m * y) m x := by
      simpa using ((hasDerivAt_id x).const_mul m).const_add c
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    rw [hext y (Ioo_subset_Icc_self hy), h y (Ioo_subset_Icc_self hy)]
  have := (hx a).unique h2
  simpa [indicator_of_mem (Ioo_subset_Icc_self hxI)] using this

end MathlibExt.MeasureTheory.IndefiniteIntegral
