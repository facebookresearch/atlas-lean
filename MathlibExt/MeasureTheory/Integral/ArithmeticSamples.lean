/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# Sampling integrable functions along arithmetic progressions

Integrating the sum of the sampled norms over a cell unfolds it to the integral over the
whole line. The resulting almost-everywhere statement depends on the chosen representative:
a periodic function equal to zero almost everywhere can spoil sampling on a prescribed null set.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

/-- **Two-sided arithmetic samples of an integrable function are absolutely summable.**
Let $f$ be a Lebesgue integrable function on the real line with values in a normed additive
commutative group. Fix $a\in\mathbb R$ and a spacing $h>0$. Integrating the sum of the norms
$\|f(x+kh)\|$, $k\in\mathbb Z$, over $(a,a+h]$ gives the integral of $\|f\|$ over the
line. For almost every $x$ in that cell the series of norms is summable.

Source: derived here. Unit-spaced decay is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.32, p. 160,
https://bass.math.uconn.edu/. The hint on p. 446 integrates the sum of absolute values of
one-sided translates on bounded windows. The two-sided identity for arbitrary spacings
and the group-valued formulation are proved here. -/
theorem arithmetic_sample_mass_and_summability {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Integrable f) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫⁻ x in Ioc a (a + h), ∑' k : ℤ, ‖f (x + k * h)‖ₑ) = (∫⁻ x, ‖f x‖ₑ) ∧
      ∀ᵐ x ∂volume.restrict (Ioc a (a + h)), Summable (fun k : ℤ ↦ ‖f (x + k * h)‖) := by
  let S := Ioc a (a + h)
  have hm (k : ℤ) : AEMeasurable (fun x ↦ ‖f (x + k * h)‖ₑ) (volume.restrict S) :=
    (hf.1.comp_measurePreserving (measurePreserving_add_right volume ((k : ℝ) * h))).restrict.eNorm
  have hi : (∫⁻ x in S, ∑' k : ℤ, ‖f (x + k * h)‖ₑ) = (∫⁻ x, ‖f x‖ₑ) := by
    rw [lintegral_tsum hm]
    have : VAddInvariantMeasure (AddSubgroup.zmultiples h) ℝ volume :=
      ⟨fun c s _ ↦ measure_preimage_add _ _ _⟩
    have H := (isAddFundamentalDomain_Ioc hh a).lintegral_eq_tsum'' (fun x ↦ ‖f x‖ₑ)
    let e := (AddSubgroup.zmultiplesEquivInt hh.ne').symm.toEquiv
    rw [← e.tsum_eq] at H
    refine (tsum_congr fun k ↦ ?_).trans H.symm
    congr 1
    funext x
    change ‖f (x + k * h)‖ₑ = ‖f ((↑(e k) : ℝ) + x)‖ₑ
    simp [e, AddSubgroup.coe_zmultiplesEquivInt_symm_apply, zsmul_eq_mul, add_comm]
  refine ⟨hi, ?_⟩
  have hs := ae_lt_top' (AEMeasurable.tsum hm) (hi.trans_ne hf.2.ne)
  filter_upwards [hs] with x hx
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne

/-- **Integer translates of an integrable real function decay for almost every starting point.**
For a Lebesgue integrable real-valued function $f$ on $\mathbb R$, the sequence $f(x+n)$
tends to zero for almost every $x$ in the closed unit interval.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.32, p. 160, https://bass.math.uconn.edu/. The hint on p. 446
obtains summability almost everywhere by integrating the absolute values over bounded windows.
The real-valued formulation is used here. -/
theorem ae_tendsto_unit_interval_nat_samples_zero {f : ℝ → ℝ} (hf : Integrable f) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), Tendsto (fun n : ℕ ↦ f (x + n)) atTop (𝓝 0) := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have H := (arithmetic_sample_mass_and_summability hf 0 zero_lt_one).2
  simp only [zero_add, mul_one] at H
  filter_upwards [H] with x hx
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Int.cast_natCast] using
    (hx.comp_injective (Nat.cast_injective (R := ℤ))).tendsto_atTop_zero

/-- **Any Borel null set of starting points in a half-open cell can defeat integer sampling.**
For each Borel null set $B$ in the real line there is a measurable integrable real function that
is zero almost everywhere on the line. For every $x\in[0,1)$ its values at $x+n$, for all
natural $n$, are identically one if $x\in B$ and identically zero otherwise.

Source: derived here to test the exceptional set in the question posed as an exercise in
Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.32,
p. 160, https://bass.math.uconn.edu/. The hint on p. 446 proves decay almost everywhere;
it does not prescribe exceptional starting points. -/
theorem exists_ae_zero_with_prescribed_arithmetic_samples {B : Set ℝ} (hB : MeasurableSet B)
    (hnull : volume B = 0) : ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f ∧ f =ᵐ[volume] 0 ∧
      ∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, f (x + n) = B.indicator (fun _ ↦ (1 : ℝ)) x := by
  let U : Set ℝ := Int.fract ⁻¹' B
  have hu : MeasurableSet U := measurable_fract hB
  have hz : volume U = 0 := by
    have hs : U ⊆ ⋃ k : ℤ, (fun x : ℝ ↦ (k : ℝ) + x) ⁻¹' B := by
      intro x hx
      refine mem_iUnion.mpr ⟨-⌊x⌋, ?_⟩
      simpa only [mem_preimage, Int.cast_neg, neg_add_eq_sub, Int.fract, U] using hx
    exact measure_mono_null hs (measure_iUnion_null fun k ↦
      (measure_preimage_add volume (k : ℝ) B).trans hnull)
  let f := U.indicator (fun _ ↦ (1 : ℝ))
  have he : f =ᵐ[volume] 0 := (measure_eq_zero_iff_ae_notMem.mp hz).mono fun x hx ↦
    indicator_of_notMem hx _
  refine ⟨f, measurable_const.indicator hu, (integrable_zero ℝ ℝ volume).congr he.symm, he, ?_⟩
  intro x hx n
  classical
  simp only [f, U, indicator_apply, mem_preimage, Int.fract_add_natCast, Int.fract_eq_self.mpr hx]

end MeasureTheory
