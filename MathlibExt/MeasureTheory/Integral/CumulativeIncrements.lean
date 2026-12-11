/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrating translated increments of a cumulative mass function

A point belongs to the window $(x,x+c]$ for a set of starting positions of length $c$ when
$c\ge0$. Computing the measure of this strip by its two sections avoids subtracting the two
possibly infinite integrals of the original cumulative mass functions.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory.Measure

private def strip (c : ℝ) : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ≤ p.1 + c}

private lemma measurable_strip (c : ℝ) : MeasurableSet (strip c) :=
  (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const c))

/-- **The integral of sliding-window mass is the window length times the total mass.**
For an s-finite Borel measure $\mu$ on the line and a real $c$, the integral with respect to
Lebesgue measure of $x\mapsto\mu((x,x+c])$ equals $\max(c,0)\mu(\mathbb R)$ in the extended
nonnegative reals. When $c\le0$ every window is empty, even if the total mass is infinite.

Source: derived here for s-finite measures. The finite-measure increment formula is posed as
an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4,
Exercise 11.13, p. 99, https://bass.math.uconn.edu/. The hint on p. 434 integrates the
indicator of the strip in the two orders. -/
theorem lintegral_sliding_window_mass (μ : Measure ℝ) [SFinite μ] (c : ℝ) :
    (∫⁻ x : ℝ, μ (Ioc x (x + c))) = ENNReal.ofReal c * μ univ := by
  calc
    _ = (volume.prod μ) (strip c) := (prod_apply (measurable_strip c)).symm
    _ = ∫⁻ y : ℝ, volume (Ico (y - c) y) ∂μ := by
      rw [prod_apply_symm (measurable_strip c)]
      apply lintegral_congr
      intro y
      congr 1
      ext x
      change (x < y ∧ y ≤ x + c) ↔ y - c ≤ x ∧ x < y
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    _ = _ := by simp [Real.volume_Ico]

local notation "F" => (fun (μ : Measure ℝ) (x : ℝ) ↦ Measure.real μ (Set.Iic x))

private lemma increment_of_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ F μ (x + c) - F μ x) ∧
      (∫ x, F μ (x + c) - F μ x) = c * μ.real univ := by
  have he (x : ℝ) : F μ (x + c) - F μ x = (μ (Ioc x (x + c))).toReal := by
    have hs : Iic (x + c) \ Iic x = Ioc x (x + c) := by ext y; simp [and_comm]
    rw [← measureReal_sdiff (Iic_subset_Iic.mpr (le_add_of_nonneg_right hc)) measurableSet_Iic, hs]
    rfl
  have hm : Measurable (fun x : ℝ ↦ μ (Ioc x (x + c))) :=
    measurable_measure_prodMk_left (measurable_strip c)
  simp_rw [he]
  constructor
  · apply integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    rw [lintegral_sliding_window_mass]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)
  · rw [integral_toReal hm.aemeasurable (Eventually.of_forall (fun _ ↦ measure_lt_top μ _)),
      lintegral_sliding_window_mass, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
    rfl

/-- **The signed integral of a translated cumulative increment records the shift.**
For a finite Borel measure $\mu$ on $\mathbb R$, put $F(x)=\mu(({-\infty},x])$. For every
real $c$, the difference $F(x+c)-F(x)$ is integrable over the line against Lebesgue measure,
and its integral equals $c\mu(\mathbb R)$, including for negative shifts.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §11.4, Exercise 11.13, p. 99, https://bass.math.uconn.edu/. The hint on p. 434
uses the indicator of the strip for positive shifts and Fubini's theorem; integrability is
made explicit here. -/
theorem integral_cumulative_increment (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun x ↦ F μ (x + c) - F μ x) ∧
      (∫ x, F μ (x + c) - F μ x) = c * μ.real univ := by
  rcases le_total 0 c with hc | hc
  · exact increment_of_nonneg μ hc
  obtain ⟨hi, he⟩ := increment_of_nonneg μ (neg_nonneg.mpr hc)
  let d (y : ℝ) := F μ (y + -c) - F μ y
  have hshift (x : ℝ) : F μ (x + c) - F μ x = -(d (x + c)) := by simp [d]
  simp_rw [hshift]
  refine ⟨(hi.comp_add_right c).neg, ?_⟩
  rw [integral_neg, integral_add_right_eq_self, show (∫ y, d y) = -c * μ.real univ from he]
  ring

/-- **The absolute integral of a cumulative increment records the magnitude of the shift.**
For a finite Borel measure $\mu$ with cumulative mass $F(x)=\mu(({-\infty},x])$, the
Lebesgue integral of $|F(x+c)-F(x)|$ over $x\in\mathbb R$ equals $|c|\mu(\mathbb R)$.

Source: derived here by monotonicity from the signed identity posed as an exercise in Richard
F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4, Exercise 11.13, p. 99,
https://bass.math.uconn.edu/. -/
theorem integral_abs_cumulative_increment (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) :
    (∫ x, |F μ (x + c) - F μ x|) = |c| * μ.real univ := by
  have hm : Monotone (F μ) := fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
  rcases le_total 0 c with hc | hc
  · have hx (x : ℝ) := sub_nonneg.mpr (hm (a := x) (le_add_of_nonneg_right hc))
    simpa only [abs_of_nonneg hc, abs_of_nonneg (hx _)] using (integral_cumulative_increment μ c).2
  · have hx (x : ℝ) := sub_nonpos.mpr (hm (b := x) (add_le_of_nonpos_right hc))
    simp_rw [abs_of_nonpos (hx _)]
    rw [abs_of_nonpos hc, integral_neg, (integral_cumulative_increment μ c).2, neg_mul]

end MeasureTheory.Measure
