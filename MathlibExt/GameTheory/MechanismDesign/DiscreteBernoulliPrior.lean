/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-point priors: interpolation is not raw quantile regularity

For `1 < h`, the Bernoulli law `ProbabilityTheory.bernoulliMeasure h 0 w` with `w = 1/h` puts
mass `1/h` at `h` and the rest at zero. The polygonal curve joining the revenue knots
`(0,0)`, `(1/h,1)` and `(1,0)` of its finite prior is concave
(`reciprocalBernoulliPrior_isRevenueCurve`, `reciprocalBernoulliPolygon_concave`). In contrast,
the raw quantile revenue `q ↦ q · v(q)`, with `v(q)` the largest support value sold with
probability at least `q`, drops to zero immediately after `q = 1/h` and is not concave
(`reciprocalBernoulli_rawRevenue_not_concave`). The law has a positive atom, so it is not
absolutely continuous with respect to Lebesgue measure.

The contrast between the concave polygonal interpolation and the non-concave raw curve is
this module's own observation; the two-point laws themselves are those of the irregular
example of Alaei, Hartline, Niazadeh, Pountourakis and Yuan, used in `DiscreteBernoulliPricing`.

## References

* S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs.
  anonymous pricing", *Games and Economic Behavior* 118 (2019), 494–510; arXiv:1507.02615v1,
  §5, Proposition 5.1: values `h^i` with probability `h^(-i)`, and `0` otherwise.
-/

@[expose] public section

open MeasureTheory Set Finset ProbabilityTheory unitInterval
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open SingleParameter

private lemma inv_pos_of_one_lt {h : ℝ} (hh : 1 < h) : 0 < h⁻¹ :=
  inv_pos.mpr (zero_lt_one.trans hh)

private lemma inv_lt_one_of_one_lt' {h : ℝ} (hh : 1 < h) : h⁻¹ < 1 := inv_lt_one_of_one_lt₀ hh

/-- For `1 < h`, the finite prior with values `0 < h` and masses `1 - 1/h` and `1/h`. -/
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

/-- For `1 < h` and `w = 1/h`, the prior's listed masses are the probabilities that the
Bernoulli law with values `h` and `0` gives to the prior's listed values. -/
theorem reciprocalBernoulliPrior_mass_eq {h : ℝ} (hh : 1 < h) {w : I} (hw : (w : ℝ) = h⁻¹)
    (i : Fin 2) :
    (bernoulliMeasure h 0 w).real {(reciprocalBernoulliPrior h hh).value i} =
      (reciprocalBernoulliPrior h hh).mass i := by
  have hn : h ≠ 0 := (zero_lt_one.trans hh).ne'
  fin_cases i
  · simp [reciprocalBernoulliPrior, hn, hw]
  · change (bernoulliMeasure h 0 w).real {h} = h⁻¹
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem w (measurableSet_singleton h) rfl
      (by simpa using hn.symm), hw]

/-- A Bernoulli law on `ℝ` with a positive weight on its first value is not absolutely
continuous with respect to Lebesgue measure: that value is an atom. -/
theorem bernoulliMeasure_not_absolutelyContinuous {x y : ℝ} {w : I} (hw : 0 < (w : ℝ)) :
    ¬ (bernoulliMeasure x y w).AbsolutelyContinuous volume := by
  intro hac
  have hnull := hac (s := {x}) (by simp)
  have hle : (w : ℝ) ≤ (bernoulliMeasure x y w).real {x} := by
    by_cases hy : y = x
    · subst hy; simp [w.2.2]
    · simp [hy]
  rw [measureReal_def, hnull] at hle
  simp at hle
  linarith

/-- The curve `q ↦ min (h q) ((1 - q) / (1 - 1/h))`; for `1 < h` it joins `(0, 0)`, `(1/h, 1)`
and `(1, 0)`. -/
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

/-- The value `h` when `q ≤ 1/h`, and `0` otherwise. -/
noncomputable def reciprocalBernoulliUpperQuantile (h q : ℝ) : ℝ := if q ≤ h⁻¹ then h else 0

/-- For `1 < h`, `w = 1/h` and `q ≤ 1`, the raw upper quantile is the largest support value
`v ∈ {0, h}` that the Bernoulli law sells with probability at least `q`. -/
theorem reciprocalBernoulliUpperQuantile_isGreatest {h q : ℝ} (hh : 1 < h) {w : I}
    (hw : (w : ℝ) = h⁻¹) (hq : q ≤ 1) :
    IsGreatest {v : ℝ | (v = 0 ∨ v = h) ∧ q ≤ (bernoulliMeasure h 0 w).real (Ici v)}
      (reciprocalBernoulliUpperQuantile h q) := by
  have hpos := zero_lt_one.trans hh
  have hs : (bernoulliMeasure h 0 w).real (Ici h) = h⁻¹ := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem w measurableSet_Ici (mem_Ici.2 le_rfl)
      (by simpa using hpos), hw]
  have hz : (bernoulliMeasure h 0 w).real (Ici 0) = 1 :=
    bernoulliMeasure_real_apply_of_mem_of_mem w measurableSet_Ici (mem_Ici.2 hpos.le)
      (mem_Ici.2 le_rfl)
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

/-- For `1 < h`, the raw quantile revenue `q ↦ q · reciprocalBernoulliUpperQuantile h q` is not
concave on `[0, 1]`. -/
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
