/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Domains.Biology.Ecology.LotkaCharacteristicRoot
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Dominance of the real root of the Lotka characteristic equation

For a net maternity function satisfying `IsNetMaternity`, if `r` is the real root of
`charFun φ r = 1`, then every complex root `z ≠ r` of `charFunComplex φ z = 1` satisfies
`Re z < r`. The complex integral is bounded by the real characteristic function at `Re z`;
the real function is strictly decreasing, which settles `Re z > r`, while for `Re z = r`
with `Im z ≠ 0` the integral triangle inequality is strict, seen on real parts.

## Definitions

* `charFunComplex`: the characteristic function at a complex argument.

## Main result

* `re_lt_of_charFunComplex_eq_one`: dominance of the real root.

Sources: F. R. Sharpe and A. J. Lotka, "A problem in age-distribution", Philos. Mag. (6) 21
(1911) 435–438; R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press
(1930), ch. II, pp. 26–27; J. H. Jones, "Population growth in continuous time", Stanford
Spring Workshop in Formal Demography, 5 May 2008, "Analyzing the characteristic equation" and
"Non-real roots", slides 12–14 and 17–20.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted

open MeasureTheory Filter Topology Real
open Domains.Biology.Ecology.LotkaCharacteristicRoot (IsNetMaternity charFun)

/-- The characteristic function at a complex argument, `∫ e^{-za} φ(a) da`. -/
noncomputable def charFunComplex (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ a : ℝ, Complex.exp (-(z * a)) * φ a

/-- The pointwise norm of the complex integrand is the real tilted integrand. -/
private theorem norm_integrand {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) (z : ℂ) (a : ℝ) :
    ‖Complex.exp (-(z * a)) * φ a‖ = Real.exp (-(z.re * a)) * φ a := by
  have hre : (-(z * (a : ℂ))).re = -(z.re * a) := by
    simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hφ.nonneg a), hre]

/-- The real part of the complex integrand. -/
private theorem re_integrand {φ : ℝ → ℝ} (z : ℂ) (a : ℝ) :
    (Complex.exp (-(z * a)) * φ a).re
      = Real.exp (-(z.re * a)) * Real.cos (z.im * a) * φ a := by
  have hre : (-(z * (a : ℂ))).re = -(z.re * a) := by
    simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have him : (-(z * (a : ℂ))).im = -(z.im * a) := by
    simp [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_re, hre, him, Real.cos_neg]

/-- The complex integrand is integrable, bounded by the real tilted integrand. -/
private theorem integrable_complex {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) (z : ℂ) :
    Integrable (fun (a : ℝ) => Complex.exp (-(z * a)) * φ a) volume := by
  have hcont : Continuous (fun a : ℝ => -(z * (a : ℂ))) :=
    (continuous_const.mul Complex.continuous_ofReal).neg
  have hmeas : Measurable (fun a : ℝ => Complex.exp (-(z * (a : ℂ))) * (φ a : ℂ)) :=
    (Complex.continuous_exp.comp hcont).measurable.mul hφ.measurable.complex_ofReal
  refine MeasureTheory.Integrable.mono' (hφ.integrable_exp z.re) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  exact le_of_eq (norm_integrand hφ z a)

/-- The integral of the pointwise norms is the real characteristic function. -/
private theorem integral_norm_eq_charFun {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) (z : ℂ) :
    (∫ (a : ℝ), ‖Complex.exp (-(z * a)) * φ a‖) = charFun φ z.re := by
  change (∫ (a : ℝ), ‖Complex.exp (-(z * a)) * φ a‖) = ∫ a, Real.exp (-(z.re * a)) * φ a
  apply MeasureTheory.integral_congr_ae
  filter_upwards with a
  exact norm_integrand hφ z a

/-- The norm of the complex integral is bounded by the real characteristic function. -/
private theorem norm_charFunComplex_le {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) (z : ℂ) :
    ‖charFunComplex φ z‖ ≤ charFun φ z.re := by
  change ‖∫ (a : ℝ), Complex.exp (-(z * a)) * φ a‖ ≤ _
  rw [← integral_norm_eq_charFun hφ z]
  exact MeasureTheory.norm_integral_le_integral_norm _

/-- A net maternity function is nonzero on a set of positive measure. -/
private theorem volume_pos_of_not_ae_eq_zero {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    0 < volume {a | φ a ≠ 0} := by
  have hne : volume {a | φ a ≠ 0} ≠ 0 := by
    intro h0
    apply hφ.not_ae_eq_zero
    exact MeasureTheory.ae_iff.mpr h0
  exact lt_of_le_of_ne' zero_le hne

/-- The real characteristic function is strictly decreasing. -/
private theorem charFun_strict {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) {s t : ℝ} (hst : s < t) :
    charFun φ t < charFun φ s := by
  have hle : ∀ a, Real.exp (-(t * a)) * φ a ≤ Real.exp (-(s * a)) * φ a := fun a => by
    by_cases ha : a < 0
    · simp [hφ.eq_zero_of_neg a ha]
    · exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst.le (le_of_not_gt ha))))
        (hφ.nonneg a)
  have hnonneg : ∀ a, 0 ≤ Real.exp (-(s * a)) * φ a - Real.exp (-(t * a)) * φ a :=
    fun a => sub_nonneg.mpr (hle a)
  have hint : Integrable
      (fun a => Real.exp (-(s * a)) * φ a - Real.exp (-(t * a)) * φ a) volume :=
    (hφ.integrable_exp s).sub (hφ.integrable_exp t)
  have hsup : {a | φ a ≠ 0} \ {0} ⊆ Function.support
      (fun a => Real.exp (-(s * a)) * φ a - Real.exp (-(t * a)) * φ a) := by
    intro a ha
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at ha
    obtain ⟨hφa, ha0⟩ := ha
    have hpos : 0 < a := by
      by_contra hcon
      have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hcon) ha0
      exact hφa (hφ.eq_zero_of_neg a hneg)
    have hφpos : 0 < φ a := lt_of_le_of_ne (hφ.nonneg a) (Ne.symm hφa)
    have hlt : Real.exp (-(t * a)) < Real.exp (-(s * a)) :=
      Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hst hpos))
    rw [Function.mem_support]
    have hlt' : Real.exp (-(t * a)) * φ a < Real.exp (-(s * a)) * φ a :=
      mul_lt_mul_of_pos_right hlt hφpos
    exact sub_ne_zero.mpr (Ne.symm (ne_of_lt hlt'))
  have hnull : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
  have hpos : 0 < volume {a | φ a ≠ 0} := volume_pos_of_not_ae_eq_zero hφ
  have hsup_pos : 0 < volume (Function.support
      (fun a => Real.exp (-(s * a)) * φ a - Real.exp (-(t * a)) * φ a)) := by
    have hmeas : volume ({a | φ a ≠ 0} \ {0}) = volume {a | φ a ≠ 0} :=
      MeasureTheory.measure_sdiff_null hnull
    have hlt : 0 < volume ({a | φ a ≠ 0} \ {0}) := by
      rw [hmeas]
      exact hpos
    exact lt_of_lt_of_le hlt (MeasureTheory.measure_mono hsup)
  have hint_pos : 0 < ∫ a,
      (Real.exp (-(s * a)) * φ a - Real.exp (-(t * a)) * φ a) :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hnonneg) hint).mpr hsup_pos
  have hsub : (∫ a, (Real.exp (-(s * a)) * φ a - Real.exp (-(t * a)) * φ a))
      = charFun φ s - charFun φ t := by
    change _ = (∫ a, Real.exp (-(s * a)) * φ a) - ∫ a, Real.exp (-(t * a)) * φ a
    exact MeasureTheory.integral_sub (hφ.integrable_exp s) (hφ.integrable_exp t)
  rw [hsub] at hint_pos
  exact sub_pos.mp hint_pos

/-- For a nonzero frequency `y`, the ages where the oscillatory factor `cos (y * a)`
equals one form a countable set. -/
private theorem countable_cos_eq_one {y : ℝ} (hy : y ≠ 0) :
    {a : ℝ | Real.cos (y * a) = 1}.Countable := by
  have hsub : {a : ℝ | Real.cos (y * a) = 1} ⊆
      Set.range (fun n : ℤ => (n : ℝ) * (2 * Real.pi) / y) := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha
    obtain ⟨n, hn⟩ := Real.cos_eq_one_iff (y * a) |>.mp ha
    refine ⟨n, ?_⟩
    change (n : ℝ) * (2 * Real.pi) / y = a
    rw [hn]
    exact mul_div_cancel_left₀ _ hy
  exact Set.Countable.mono hsub (Set.countable_range _)

/-- For nonreal `z`, the integral of norms strictly exceeds the integral of real parts. -/
private theorem integral_sub_norm_re_pos {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) {z : ℂ}
    (hy : z.im ≠ 0) :
    0 < ∫ (a : ℝ), (‖Complex.exp (-(z * a)) * φ a‖ - (Complex.exp (-(z * a)) * φ a).re) := by
  have h_int := integrable_complex hφ z
  have hnonneg : ∀ (a : ℝ),
      0 ≤ ‖Complex.exp (-(z * a)) * φ a‖ - (Complex.exp (-(z * a)) * φ a).re := by
    intro a
    have hle : (Complex.exp (-(z * a)) * φ a).re ≤ ‖Complex.exp (-(z * a)) * φ a‖ := by
      have h := RCLike.re_le_norm (Complex.exp (-(z * a)) * φ a)
      simpa [RCLike.re_to_complex] using h
    exact sub_nonneg.mpr hle
  have hint : Integrable
      (fun (a : ℝ) => ‖Complex.exp (-(z * a)) * φ a‖ - (Complex.exp (-(z * a)) * φ a).re) volume :=
    h_int.norm.sub h_int.re
  have hsup : {a | φ a ≠ 0} \ {a | Real.cos (z.im * a) = 1} ⊆ Function.support
      (fun (a : ℝ) => ‖Complex.exp (-(z * a)) * φ a‖ - (Complex.exp (-(z * a)) * φ a).re) := by
    intro a ha
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at ha
    obtain ⟨hφa, hcos⟩ := ha
    have hφpos : 0 < φ a := lt_of_le_of_ne (hφ.nonneg a) (Ne.symm hφa)
    have hE : 0 < Real.exp (-(z.re * a)) := Real.exp_pos _
    have hcos' : Real.cos (z.im * a) < 1 := lt_of_le_of_ne (Real.cos_le_one _) hcos
    have hu : ‖Complex.exp (-(z * a)) * φ a‖ - (Complex.exp (-(z * a)) * φ a).re
        = Real.exp (-(z.re * a)) * φ a * (1 - Real.cos (z.im * a)) := by
      rw [norm_integrand hφ z a, re_integrand z a]
      ring
    rw [Function.mem_support, hu]
    exact ne_of_gt (mul_pos (mul_pos hE hφpos) (sub_pos.mpr hcos'))
  have hnull : volume {a | Real.cos (z.im * a) = 1} = 0 :=
    (countable_cos_eq_one hy).measure_zero volume
  have hpos : 0 < volume {a | φ a ≠ 0} := volume_pos_of_not_ae_eq_zero hφ
  have hsup_pos : 0 < volume (Function.support
      (fun (a : ℝ) => ‖Complex.exp (-(z * a)) * φ a‖ - (Complex.exp (-(z * a)) * φ a).re)) := by
    have hmeas : volume ({a | φ a ≠ 0} \ {a | Real.cos (z.im * a) = 1})
        = volume {a | φ a ≠ 0} := MeasureTheory.measure_sdiff_null hnull
    have hlt : 0 < volume ({a | φ a ≠ 0} \ {a | Real.cos (z.im * a) = 1}) := by
      rw [hmeas]
      exact hpos
    exact lt_of_lt_of_le hlt (MeasureTheory.measure_mono hsup)
  exact (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hnonneg) hint).mpr hsup_pos

/-- **Dominance of the real root** (Lotka; Jones 2008). Assuming `IsNetMaternity φ` (so `φ`
vanishes outside a bounded reproductive span), if `r` is the real root of `charFun φ r = 1`,
then since `φ` is a density, every complex root `z ≠ r` of `∫ e^{-za} φ(a) da = 1` satisfies
`Re z < r`. (For a law on an arithmetic lattice of span `d` this fails: `r + 2πik/d` are roots.)

Source: Jones, "Population growth in continuous time" (2008), slides 12 and 17–20,
eqs. (10)–(12). -/
public theorem re_lt_of_charFunComplex_eq_one {φ : ℝ → ℝ} (hφ : IsNetMaternity φ)
    {r : ℝ} (hr : charFun φ r = 1) {z : ℂ} (hz : charFunComplex φ z = 1) (hzr : z ≠ r) :
    z.re < r := by
  by_contra hcon
  have hle : r ≤ z.re := le_of_not_gt hcon
  have hnorm_le : ‖charFunComplex φ z‖ ≤ charFun φ z.re := norm_charFunComplex_le hφ z
  have habs : ‖charFunComplex φ z‖ = 1 := by rw [hz, norm_one]
  rw [habs] at hnorm_le
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hy : z.im ≠ 0 := by
      intro him
      apply hzr
      apply Complex.ext
      · rw [Complex.ofReal_re]
        exact heq.symm
      · rw [Complex.ofReal_im]
        exact him
    have hpos := integral_sub_norm_re_pos hφ hy
    have h_int := integrable_complex hφ z
    have hnorm_eq1 : (∫ (a : ℝ), ‖Complex.exp (-(z * a)) * φ a‖) = 1 := by
      rw [integral_norm_eq_charFun hφ z, ← heq, hr]
    have hre_eq : (∫ (a : ℝ), (Complex.exp (-(z * a)) * φ a).re) = 1 := by
      have h1 := integral_re h_int
      have hz' : (∫ (a : ℝ), Complex.exp (-(z * a)) * φ a) = 1 := hz
      simpa [RCLike.re_to_complex, hz', Complex.one_re] using h1
    have hsub : (∫ (a : ℝ), (‖Complex.exp (-(z * a)) * φ a‖ - (Complex.exp (-(z * a)) * φ a).re))
        = (∫ (a : ℝ), ‖Complex.exp (-(z * a)) * φ a‖)
          - ∫ (a : ℝ), (Complex.exp (-(z * a)) * φ a).re :=
      MeasureTheory.integral_sub h_int.norm h_int.re
    rw [hsub, hnorm_eq1, hre_eq] at hpos
    simp at hpos
  · have hlt' : charFun φ z.re < charFun φ r := charFun_strict hφ hlt
    rw [hr] at hlt'
    exact lt_irrefl 1 (lt_of_le_of_lt hnorm_le hlt')

end WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted
