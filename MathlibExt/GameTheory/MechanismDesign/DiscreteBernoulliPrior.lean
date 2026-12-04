/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuation
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-point priors: interpolation is not raw quantile regularity

The law puts mass `1/h` at `h > 1` and the rest at zero. The polygonal curve joins
`(0,0)`, `(1/h,1)`, and `(1,0)` and is concave. In contrast, the raw quantile revenue
drops to zero immediately after the positive knot and is not concave. The law also
has a positive atom, so it does not admit a density with respect to Lebesgue measure.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open SingleParameter

private lemma inv_pos_of_one_lt {h : ℝ} (hh : 1 < h) : 0 < h⁻¹ :=
  inv_pos.mpr (zero_lt_one.trans hh)

private lemma inv_lt_one_of_one_lt' {h : ℝ} (hh : 1 < h) : h⁻¹ < 1 := inv_lt_one_of_one_lt₀ hh

/-- A two-point law, with high value `h` and high probability `1/h` when `1 < h`. -/
noncomputable def reciprocalBernoulli (h : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - h⁻¹) • Measure.dirac 0 + ENNReal.ofReal h⁻¹ • Measure.dirac h

/-- The reciprocal Bernoulli law is normalized when its two weights are positive. -/
theorem isProbabilityMeasure_reciprocalBernoulli {h : ℝ} (hh : 1 < h) :
    IsProbabilityMeasure (reciprocalBernoulli h) := by
  constructor
  simp only [reciprocalBernoulli, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (inv_lt_one_of_one_lt' hh).le)
    (inv_pos_of_one_lt hh).le, sub_add_cancel, ENNReal.ofReal_one]

open Classical in
/-- The real probability of a measurable event is the sum of the two included masses. -/
theorem reciprocalBernoulli_real_apply {h : ℝ} (hh : 1 < h) {s : Set ℝ} (hs : MeasurableSet s) :
    (reciprocalBernoulli h).real s =
      (if 0 ∈ s then 1 - h⁻¹ else 0) + (if h ∈ s then h⁻¹ else 0) := by
  classical
  simp only [reciprocalBernoulli, measureReal_def, add_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply]
  split_ifs <;> simp [ENNReal.toReal_add, ENNReal.toReal_ofReal,
    (inv_pos_of_one_lt hh).le, (inv_lt_one_of_one_lt' hh).le]

/-- The finite prior recording exactly the two values and masses of the law. -/
noncomputable def reciprocalBernoulliPrior (h : ℝ) (hh : 1 < h) : FiniteValuePrior 1 where
  value i := if i = 0 then 0 else h
  strictMono_value := by
    intro i j hij
    have hpos : 0 < h := zero_lt_one.trans hh
    fin_cases i <;> fin_cases j <;> simp_all
  mass i := if i = 0 then 1 - h⁻¹ else h⁻¹
  mass_pos := by
    intro i
    fin_cases i <;> simp [sub_pos.mpr (inv_lt_one_of_one_lt' hh), inv_pos_of_one_lt hh]
  sum_mass := by simp [Fin.sum_univ_two]

/-- The prior's listed probabilities agree with the measure at its listed values. -/
theorem reciprocalBernoulliPrior_mass_eq {h : ℝ} (hh : 1 < h) (i : Fin 2) :
    (reciprocalBernoulli h).real {(reciprocalBernoulliPrior h hh).value i} =
      (reciprocalBernoulliPrior h hh).mass i := by
  have hn : h ≠ 0 := (zero_lt_one.trans hh).ne'
  rw [reciprocalBernoulli_real_apply hh (measurableSet_singleton _)]
  fin_cases i <;> simp [reciprocalBernoulliPrior, hn, Ne.symm hn]

/-- The positive atom rules out absolute continuity with respect to Lebesgue measure. -/
theorem reciprocalBernoulli_not_absolutelyContinuous {h : ℝ} (hh : 1 < h) :
    ¬ (reciprocalBernoulli h).AbsolutelyContinuous volume := by
  intro hac
  have hnull := hac (s := {h}) (by simp)
  have ha := reciprocalBernoulli_real_apply hh (measurableSet_singleton h)
  simp [measureReal_def, hnull, (zero_lt_one.trans hh).ne] at ha

/-- The polygonal interpolation of the reciprocal Bernoulli revenue knots. -/
noncomputable def reciprocalBernoulliPolygon (h q : ℝ) : ℝ :=
  min (h * q) ((1 - q) / (1 - h⁻¹))

/-- The polygonal curve is concave: it is the minimum of two affine functions. -/
theorem reciprocalBernoulliPolygon_concave (h : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (reciprocalBernoulliPolygon h) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [reciprocalBernoulliPolygon, smul_eq_mul]
  apply le_min
  · calc
      _ ≤ a * (h * x) + b * (h * y) := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      _ = _ := by ring
  · calc
      _ ≤ a * ((1 - x) / (1 - h⁻¹)) + b * ((1 - y) / (1 - h⁻¹)) := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      _ = _ := by
        simp only [div_eq_mul_inv]
        linear_combination ((1 - h⁻¹)⁻¹) * hab

/-- The polygon is the interpolation of the actual finite prior's adjacent revenue knots. -/
theorem reciprocalBernoulliPrior_isRevenueCurve {h : ℝ} (hh : 1 < h) :
    (reciprocalBernoulliPrior h hh).IsRevenueCurve (reciprocalBernoulliPolygon h) := by
  let P := reciprocalBernoulliPrior h hh
  have hp : 0 < h := zero_lt_one.trans hh
  have hi : h * h⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hd : 0 < 1 - h⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt' hh)
  have Q0 : P.tailQuantile 0 = 1 := P.tailQuantile_zero
  have Q2 : P.tailQuantile 2 = 0 := P.tailQuantile_last
  have Q1 : P.tailQuantile 1 = h⁻¹ := by
    have he := P.tailQuantile_sub_tailQuantile_succ (1 : Fin 2)
    change P.tailQuantile 1 - P.tailQuantile 2 = P.mass 1 at he
    rw [Q2, sub_zero] at he
    simpa [P, reciprocalBernoulliPrior] using he
  have R0 : P.revenueKnot 0 = 0 := by
    simp [FiniteValuePrior.revenueKnot, P, reciprocalBernoulliPrior]
  have R1 : P.revenueKnot 1 = 1 := by
    unfold FiniteValuePrior.revenueKnot
    rw [dite_eq_left (show (1 : Fin 3).val < 2 by decide), Q1]
    change h * h⁻¹ = 1
    exact hi
  have R2 : P.revenueKnot 2 = 0 := by norm_num [FiniteValuePrior.revenueKnot]
  intro i t ht
  fin_cases i
  · change reciprocalBernoulliPolygon h
      ((1 - t) * P.tailQuantile 1 + t * P.tailQuantile 0) =
        (1 - t) * P.revenueKnot 1 + t * P.revenueKnot 0
    rw [Q1, Q0, R1, R0]
    simp only [reciprocalBernoulliPolygon, mul_one, mul_zero, add_zero]
    have he : (1 - ((1 - t) * h⁻¹ + t)) / (1 - h⁻¹) = 1 - t := by
      apply (div_eq_iff hd.ne').2
      ring
    rw [he, min_eq_right]
    nlinarith [congrArg ((1 - t) * ·) hi, mul_nonneg hp.le ht.1]
  · change reciprocalBernoulliPolygon h
      ((1 - t) * P.tailQuantile 2 + t * P.tailQuantile 1) =
        (1 - t) * P.revenueKnot 2 + t * P.revenueKnot 1
    rw [Q2, Q1, R2, R1]
    simp only [reciprocalBernoulliPolygon, mul_one, mul_zero, zero_add]
    have he : h * (t * h⁻¹) = t := by rw [mul_left_comm, hi, mul_one]
    rw [he, min_eq_left]
    apply (le_div_iff₀ hd).2
    linarith [ht.2]

/-- The un-interpolated upper quantile of the two-point support. -/
noncomputable def reciprocalBernoulliUpperQuantile (h q : ℝ) : ℝ := if q ≤ h⁻¹ then h else 0

/-- The raw upper quantile is the highest support price with sale probability at least `q`. -/
theorem reciprocalBernoulliUpperQuantile_isGreatest {h q : ℝ} (hh : 1 < h) (hq : q ≤ 1) :
    IsGreatest {v : ℝ | (v = 0 ∨ v = h) ∧ q ≤ (reciprocalBernoulli h).real (Ici v)}
      (reciprocalBernoulliUpperQuantile h q) := by
  have hpos := zero_lt_one.trans hh
  have hs : (reciprocalBernoulli h).real (Ici h) = h⁻¹ := by
    simp [reciprocalBernoulli_real_apply hh measurableSet_Ici, not_le.mpr hpos]
  have hz : (reciprocalBernoulli h).real (Ici 0) = 1 := by
    simp [reciprocalBernoulli_real_apply hh measurableSet_Ici, hpos.le]
  by_cases hq' : q ≤ h⁻¹
  · rw [reciprocalBernoulliUpperQuantile, ite_eq_left hq']
    refine ⟨⟨Or.inr rfl, hs ▸ hq'⟩, ?_⟩
    rintro v ⟨(rfl | rfl), _⟩
    · exact hpos.le
    · exact le_rfl
  · rw [reciprocalBernoulliUpperQuantile, ite_eq_right hq']
    refine ⟨⟨Or.inl rfl, hz ▸ hq⟩, ?_⟩
    rintro v ⟨(rfl | rfl), hv⟩
    · exact le_rfl
    · exact (hq' (hs ▸ hv)).elim

/-- Multiplying the raw quantile by its quantile level does not give a concave curve. -/
theorem reciprocalBernoulli_rawRevenue_not_concave {h : ℝ} (hh : 1 < h) :
    ¬ ConcaveOn ℝ (Icc 0 1) (fun q => q * reciprocalBernoulliUpperQuantile h q) := by
  intro hc
  have hpos := zero_lt_one.trans hh
  have hinv := inv_lt_one_of_one_lt' hh
  have hm : ¬ (1 / 2 : ℝ) * h⁻¹ + (1 / 2) * 1 ≤ h⁻¹ := by linarith
  have hi : h⁻¹ * h = 1 := inv_mul_cancel₀ hpos.ne'
  have hz : ¬ (1 : ℝ) ≤ h⁻¹ := not_le.mpr hinv
  rcases hc with ⟨_, hconc⟩
  have hle := hconc (x := h⁻¹) (y := 1) ⟨(inv_pos_of_one_lt hh).le, hinv.le⟩
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hm' : ¬ (1 / 2 : ℝ) * h⁻¹ + (1 / 2) ≤ h⁻¹ := by linarith
  norm_num [smul_eq_mul, reciprocalBernoulliUpperQuantile, hi, hz, hm, hm'] at hle

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
