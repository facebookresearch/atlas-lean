/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two adjacent diagonal strips with unequal iterated integrals

Vertical sections cancel because the two intervals have equal length. The boundary at the
vertical axis truncates the horizontal sections, leaving a tent of area one.
-/

public section

open MeasureTheory Set Filter

namespace MeasureTheory

local notation "band" => (fun (a x y : ℝ) ↦ Set.indicator (Set.Ico (x + a) (x + a + 1))
  (fun _ ↦ (1 : ℝ)) y)
local notation "tent" => (fun y : ℝ ↦ Set.indicator (Set.Ioc 0 1) (fun t ↦ t) y +
  Set.indicator (Set.Ioc 1 2) (fun t ↦ 2 - t) y)

/-- **The signed indicator of two adjacent unit-width diagonal strips.**
On $\mathbb R^2$, the function is zero for $x<0$. For $x\ge0$ it is one if $x\le y<x+1$,
minus one if $x+1\le y<x+2$, and zero otherwise.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §11.4, Exercise 11.11, p. 99, https://bass.math.uconn.edu/. The exercise
specifies these two strips and their signs. -/
@[expose] noncomputable def diagonalStripDifference (x y : ℝ) : ℝ :=
  if 0 ≤ x then band 0 x y - band 1 x y else 0

/-- **The signed diagonal-strip function is Borel measurable on the plane.**
For the two unit-width strips with $x\ge0$, their signed indicator, viewed as a single real
function of $(x,y)$, is measurable for the product of the real Borel σ-algebras.

Source: derived here for the function specified in the problem posed as an exercise in Richard
F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4, Exercise 11.11, p. 99,
https://bass.math.uconn.edu/. -/
theorem measurable_diagonalStripDifference :
    Measurable (Function.uncurry diagonalStripDifference) := by
  have hm (a : ℝ) : Measurable (fun p : ℝ × ℝ ↦ band a p.1 p.2) := by
    simp only [indicator_apply, mem_Ico]
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_le (measurable_fst.add_const a) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_fst.add_const a).add_const 1))
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst) ((hm 0).sub (hm 1))
    measurable_const

private lemma band_row_integrable (a x : ℝ) : Integrable (band a x) :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (measure_Ico_lt_top.ne))

private lemma band_row_integral (a x : ℝ) : (∫ y, band a x y) = 1 := by
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico]
  simp

private lemma col_ae (a y : ℝ) :
    (fun x : ℝ ↦ if 0 ≤ x then band a x y else 0) =ᵐ[volume]
      (Ioc (max 0 (y - a - 1)) (y - a)).indicator (fun _ ↦ (1 : ℝ)) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  have hmem : x ∈ Ioc (max 0 (y - a - 1)) (y - a) ↔ 0 ≤ x ∧ y ∈ Ico (x + a) (x + a + 1) := by
    simp only [mem_Ioc, mem_Ico, max_lt_iff]
    constructor <;> intro h <;> grind
  by_cases h : 0 ≤ x <;> by_cases h' : y ∈ Ico (x + a) (x + a + 1) <;>
    simp [h, h', hmem]

private lemma col_facts (a y : ℝ) :
    Integrable (fun x : ℝ ↦ if 0 ≤ x then band a x y else 0) ∧
      (∫ x : ℝ, if 0 ≤ x then band a x y else 0) = max (y - a - max 0 (y - a - 1)) 0 := by
  have he := col_ae a y
  constructor
  · apply Integrable.congr _ he.symm
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  · rw [integral_congr_ae he, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp

/-- **The vertical section integrals vanish and the horizontal ones form a tent.**
Each one-variable section of the signed diagonal strips is Lebesgue integrable. At every $x$
the integral in $y$ is zero. At a fixed $y$ the integral in $x$ is $y$ for $0<y\le1$,
$2-y$ for $1<y\le2$, and zero otherwise.

Source: derived here for the strips specified in the problem posed as an exercise in Richard
F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4, Exercise 11.11, p. 99,
https://bass.math.uconn.edu/. -/
theorem diagonalStripDifference_sections :
    (∀ x, Integrable (diagonalStripDifference x) ∧ (∫ y, diagonalStripDifference x y) = 0) ∧
      ∀ y, Integrable (fun x ↦ diagonalStripDifference x y) ∧
        (∫ x, diagonalStripDifference x y) = tent y := by
  constructor
  · intro x
    by_cases hx : 0 ≤ x
    · have he : diagonalStripDifference x = fun y ↦ band 0 x y - band 1 x y := by
        funext y
        simp only [diagonalStripDifference, ite_eq_left hx]
      rw [he]
      exact ⟨(band_row_integrable 0 x).sub (band_row_integrable 1 x), by
        rw [integral_sub (band_row_integrable 0 x) (band_row_integrable 1 x),
          band_row_integral, band_row_integral, sub_self]⟩
    · have he : diagonalStripDifference x = fun _ ↦ 0 := by
        funext y
        simp [diagonalStripDifference, hx]
      simp [he]
  · intro y
    have he (x : ℝ) : diagonalStripDifference x y =
        (if 0 ≤ x then band 0 x y else 0) - (if 0 ≤ x then band 1 x y else 0) := by
      by_cases hx : 0 ≤ x <;> simp [diagonalStripDifference, hx]
    simp_rw [he]
    refine ⟨(col_facts 0 y).1.sub (col_facts 1 y).1, ?_⟩
    rw [integral_sub (col_facts 0 y).1 (col_facts 1 y).1, (col_facts 0 y).2, (col_facts 1 y).2]
    simp only [sub_zero, indicator_apply, mem_Ioc, max_def]
    split_ifs <;> grind

private lemma tent_area : (∫ y : ℝ, tent y) = 1 := by
  have h₁ : IntegrableOn (fun t : ℝ ↦ t) (Ioc 0 1) :=
    (continuous_id.integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)).mono_set
      Ioc_subset_Icc_self
  have h₂ := ((continuous_const.sub continuous_id).integrableOn_Icc
    (μ := volume) (a := (1 : ℝ)) (b := 2) (f := fun t : ℝ ↦ 2 - t)).mono_set Ioc_subset_Icc_self
  rw [integral_add (h₁.integrable_indicator measurableSet_Ioc) (h₂.integrable_indicator
    measurableSet_Ioc), integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun x ↦ x)
      intervalIntegrable_const (continuous_id.intervalIntegrable 1 2),
    intervalIntegral.integral_const, integral_id, integral_id]
  norm_num

/-- **Integrating the two diagonal strips in opposite orders gives zero and one.**
For Lebesgue measure on the real line, integrating the signed strip function first in $y$ and
then in $x$ gives zero, whereas integrating first in $x$ and then in $y$ gives one. The function
is not integrable for product Lebesgue measure, so the integrability hypothesis of Fubini's
theorem is not satisfied.

Source: the unequal iterated integrals and their compatibility with Fubini's theorem are posed
as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4,
Exercise 11.11, p. 99, https://bass.math.uconn.edu/. The exact values are derived here. -/
theorem diagonalStripDifference_iterated :
    (∫ x : ℝ, ∫ y : ℝ, diagonalStripDifference x y) = 0 ∧
      (∫ y : ℝ, ∫ x : ℝ, diagonalStripDifference x y) = 1 ∧
      ¬Integrable (Function.uncurry diagonalStripDifference) (volume.prod volume) := by
  obtain ⟨hr, hc⟩ := diagonalStripDifference_sections
  have hrow : (∫ x : ℝ, ∫ y : ℝ, diagonalStripDifference x y) = 0 := by
    simp_rw [(hr _).2, integral_zero]
  have hcol : (∫ y : ℝ, ∫ x : ℝ, diagonalStripDifference x y) = 1 := by
    simpa only [(hc _).2] using tent_area
  refine ⟨hrow, hcol, fun hi ↦ ?_⟩
  have he := integral_integral_swap (f := diagonalStripDifference) hi
  linarith

end MeasureTheory
