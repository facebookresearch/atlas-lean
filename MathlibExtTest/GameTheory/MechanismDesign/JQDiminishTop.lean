/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiminishTop
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for one DIMINISH step with linear odds below the top

* **A constructed buyer.** `diminishTop_data` is applied to the curve `r₀` of the odds `p` on
  `(0, 2)`.
* **Linear odds on the closed interval.** For `U > 0` and `λ > 0`, the curve of the odds `p/λ`
  on `(0, U)` has `odds = p/λ` on all of `(0, U]` (`odds_curve_linear`), so the hypotheses hold
  for an actual value law. The sign of `λ` matters: odds are nonnegative, so for `λ = -1` the
  curve's odds at `1` are not `-1` (`odds_curve_linear_neg_control`).
* **Exact numbers.** For `U = 2`, `λ = 1` and `Δ = log (3/2)` (`e^{-Δ} = 2/3`, residual `1/3`):
  the old law has `Pr[value < 2] = 2/3` and `Pr[value ≥ 2] = 1/3`; the new odds are `3 p` on
  `(0, 2]`, the new top atom is `1/7`, `F̄(2) = 6/7`, and `2` is a monopoly price of the new law.
* **Vanishing residual.** For `Δ = log 2` the residual is `0` and the totalized formula is `0`
  on the nonempty interval `(0, 2]`.
* **Controls.** At zero residual the curve built from the totalized formula puts all of its mass
  at `2` (`F̄(2) = 0`), while the closed form gives `F̄(2) = 1` (the source's removal): the
  closed-form conclusion of `diminishTop_data` fails without the positive residual. The update is
  not extended above `U`: the new law sells `3` with probability `0`, not `1/(1 + 9)`. The new
  atom `1/7` differs from the old `1/3`.
-/

open Real Set Filter Topology MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.OddsCurve
open MathlibExt.GameTheory.MechanismDesign.JQTopAtom

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiminishTop

/-- For `U > 0` and `λ > 0`, the curve of the linear odds `p/λ` on `(0, U)` has `odds = p/λ`
on `(0, U]`. -/
theorem odds_curve_linear {U lam : ℝ} (hU : 0 < U) (hlam : 0 < lam) :
    ∀ p ∈ Ioc 0 U, odds (curveOfOdds U fun p => p / lam) p = p / lam := by
  have h := oddsData_linear hU hlam
  have hlim : Tendsto (fun p : ℝ => p / lam) (𝓝[<] U) (𝓝 (U / lam)) :=
    ((continuous_id.div_const _).tendsto U).mono_left nhdsWithin_le_nhds
  intro p hp
  have hS : sellQuantile (curveOfOdds U fun p => p / lam) p = 1 / (1 + p / lam) := by
    rcases eq_or_lt_of_le hp.2 with he | hlt
    · rw [he]; exact h.sellQuantile_curve_top_of_tendsto hlim
    · exact h.sellQuantile_curve ⟨hp.1, hlt⟩
  have hq : 0 < 1 / (1 + p / lam) := by have := div_pos hp.1 hlam; positivity
  rw [odds_eq h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge (hS ▸ hq), hS]
  field_simp
  ring

/-- **Control: `λ > 0` is needed.** For `λ = -1`, `U = 2` and `p = 1`, the odds of the curve are
nonnegative (a quotient of measures), so they are not `p/λ = -1`. -/
theorem odds_curve_linear_neg_control :
    odds (curveOfOdds 2 fun p => p / (-1 : ℝ)) 1 ≠ 1 / (-1 : ℝ) := by
  have h : 0 ≤ odds (curveOfOdds 2 fun p => p / (-1 : ℝ)) 1 :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  intro he
  rw [he] at h
  norm_num at h

/-! ### The constructed buyer and one step -/

/-- The constructed buyer: odds `p` on `(0, 2]`. -/
noncomputable abbrev r₀ : ℝ → ℝ := curveOfOdds 2 fun p => p / 1

theorem exp_neg_log_three_halves : Real.exp (-Real.log (3 / 2)) = 2 / 3 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- The updated odds for `Δ = log (3/2)`. -/
noncomputable abbrev Yb (p : ℝ) : ℝ :=
  topOdds (1 - Real.exp (-Real.log (3 / 2))) (Real.exp (-Real.log (3 / 2))) p (odds r₀ p)

/-- The new buyer. -/
noncomputable abbrev rb : ℝ → ℝ := curveOfOdds 2 Yb

/-- The updated odds are `3p` on `(0, 2]`. -/
theorem Yb_eq {p : ℝ} (hp : p ∈ Ioc 0 2) : Yb p = p / (1 / 3) := by
  simp only [Yb, topOdds, odds_curve_linear (by norm_num) one_pos p hp, exp_neg_log_three_halves]
  have := hp.1.ne'
  field_simp
  ring

theorem rb_eq : rb = curveOfOdds 2 fun p => p / (1 / 3) :=
  curveOfOdds_congr fun _ hp => Yb_eq ⟨hp.1, hp.2.le⟩

/-- **Exact numbers.** The old law has `Pr[value < 2] = 2/3` and `Pr[value ≥ 2] = 1/3`; the new
top atom is `1/7` and the new left CDF at `2` is `6/7`. -/
theorem step_numbers :
    (valueLaw r₀).real (Iio 2) = 2 / 3 ∧ (valueLaw r₀).real (Ici 2) = 1 / 3 ∧
      (valueLaw rb).real (Ici 2) = 1 / 7 ∧ (valueLaw rb).real (Iio 2) = 6 / 7 := by
  obtain ⟨-, -, -, -, -, -, -, hatom, -, hFb, -, -, -, -⟩ :=
    diminishTop_data (r := r₀) (lam := 1) (U := 2) (γ := 2)
    (D := Real.log (3 / 2)) (oddsData_linear (by norm_num) one_pos).concaveOn_curve
    (oddsData_linear (by norm_num) one_pos).continuousOn_curve
    (oddsData_linear (by norm_num) one_pos).curve_zero (by norm_num) le_rfl one_pos
    (Real.log_nonneg (by norm_num)) (by rw [exp_neg_log_three_halves]; norm_num)
    (odds_curve_linear (by norm_num) one_pos)
  have h := oddsData_linear (U := 2) (by norm_num) one_pos
  have hS0 : sellQuantile r₀ 2 = 1 / 3 := by
    rw [h.sellQuantile_curve_top_of_tendsto
      (((continuous_id.div_const _).tendsto 2).mono_left nhdsWithin_le_nhds)]
    norm_num
  have hF0 : (valueLaw r₀).real (Iio 2) = 2 / 3 := by
    rw [valueLaw_real_Iio h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge, hS0]; norm_num
  have h6 : Yb 2 = 6 := by rw [Yb_eq ⟨by norm_num, le_rfl⟩]; norm_num
  refine ⟨hF0, ?_, ?_, ?_⟩
  · rw [valueLaw_real_Ici h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge, hS0]
  · change (valueLaw rb).real (Ici 2) = 1 / (1 + Yb 2) at hatom
    rw [hatom, h6]; norm_num
  · change (valueLaw rb).real (Iio 2) = 2 * (valueLaw r₀).real (Iio 2) /
      (2 * Real.exp (-Real.log (3 / 2)) + (2 - 1) * (valueLaw r₀).real (Iio 2) *
        (1 - Real.exp (-Real.log (3 / 2)))) at hFb
    rw [hFb, hF0, exp_neg_log_three_halves]; norm_num

/-- **`2` is a monopoly price of the new law**, through `isMonopoly_iff`. -/
theorem monopoly_two : ∀ p, revenue rb p ≤ revenue rb 2 := by
  obtain ⟨hconc, hcont, h0, -, hmax, hrev, hsell, -⟩ :=
    diminishTop_data (r := r₀) (lam := 1) (U := 2) (γ := 2)
    (D := Real.log (3 / 2)) (oddsData_linear (by norm_num) one_pos).concaveOn_curve
    (oddsData_linear (by norm_num) one_pos).continuousOn_curve
    (oddsData_linear (by norm_num) one_pos).curve_zero (by norm_num) le_rfl one_pos
    (Real.log_nonneg (by norm_num)) (by rw [exp_neg_log_three_halves]; norm_num)
    (odds_curve_linear (by norm_num) one_pos)
  have h1 : 0 ≤ rb 1 := by
    rw [rb_eq]; exact (oddsData_linear (U := 2) (by norm_num) (by norm_num)).curve_one_nonneg
  refine (isMonopoly_iff hconc hcont h0.ge h1 2).2 ⟨?_, ?_⟩
  · change sellQuantile rb 2 = _ at hsell
    rw [hsell]; exact hmax
  · change sellQuantile rb 2 = _ at hsell
    rw [hsell]; exact hrev

/-! ### Zero residual -/

theorem exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- **Vanishing residual.** For `λ = 1` and `Δ = log 2` the totalized formula is `0` on the
nonempty interval `(0, 2]`. -/
theorem vanish_instance : (1 : ℝ) ∈ Ioc 0 2 ∧
    ∀ p ∈ Ioc (0 : ℝ) 2,
      topOdds (1 - Real.exp (-Real.log 2)) (Real.exp (-Real.log 2)) p (p / 1) = 0 :=
  ⟨⟨by norm_num, by norm_num⟩, topOdds_eq_zero_of_residual_eq_zero one_pos
    (by rw [exp_neg_log_two]; norm_num)⟩

/-- Zero odds on `(0, 2)` are admissible. -/
theorem oddsData_zero : OddsData 2 fun _ => 0 where
  pos := by norm_num
  nonneg := fun _ _ => le_rfl
  mono := monotoneOn_const
  convex := convexOn_const 0 (convex_Ioo 0 2)
  lim_zero := tendsto_const_nhds

/-- **Control: the positive residual is needed.** At zero residual, the curve built from the
totalized formula has `F̄(2) = 0` (all of its mass at `2`), but the closed form of
`diminishTop_data` gives `1`. -/
theorem vanish_control :
    (valueLaw (curveOfOdds 2 fun p =>
        topOdds (1 - Real.exp (-Real.log 2)) (Real.exp (-Real.log 2)) p (odds r₀ p))).real
        (Iio 2) = 0 ∧
      2 * (valueLaw r₀).real (Iio 2) / (2 * Real.exp (-Real.log 2) + (2 - 1) *
        (valueLaw r₀).real (Iio 2) * (1 - Real.exp (-Real.log 2))) = 1 := by
  have h := oddsData_linear (U := 2) (by norm_num) one_pos
  have hcongr : (curveOfOdds 2 fun p =>
      topOdds (1 - Real.exp (-Real.log 2)) (Real.exp (-Real.log 2)) p (odds r₀ p)) =
      curveOfOdds 2 fun _ => 0 := curveOfOdds_congr fun p hp => by
    rw [odds_curve_linear (by norm_num) one_pos p ⟨hp.1, hp.2.le⟩]
    exact topOdds_eq_zero_of_residual_eq_zero one_pos (by rw [exp_neg_log_two]; norm_num) p
      ⟨hp.1, hp.2.le⟩
  have hz := oddsData_zero
  have hS : sellQuantile (curveOfOdds 2 fun _ => (0 : ℝ)) 2 = 1 := by
    rw [hz.sellQuantile_curve_top_of_tendsto tendsto_const_nhds]; norm_num
  have hS0 : sellQuantile r₀ 2 = 1 / 3 := by
    rw [h.sellQuantile_curve_top_of_tendsto
      (((continuous_id.div_const _).tendsto 2).mono_left nhdsWithin_le_nhds)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hcongr, valueLaw_real_Iio hz.concaveOn_curve hz.continuousOn_curve hz.curve_zero.ge, hS]
    norm_num
  · rw [valueLaw_real_Iio h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge, hS0,
      exp_neg_log_two]
    norm_num

/-- **Control: no update above `U`.** The new law sells `3` with probability `0`, while the
formula `1/(1 + 3·3)` of the linear odds would give `1/10`. -/
theorem above_top_control : sellQuantile rb 3 = 0 ∧ sellQuantile rb 3 ≠ 1 / (1 + 3 / (1 / 3)) := by
  rw [rb_eq, (oddsData_linear (U := 2) (by norm_num) (by norm_num)).sellQuantile_curve_of_lt
    (by norm_num)]
  norm_num

/-- **Control: the atom shrinks.** The new top atom `1/7` is not the old `1/3`. -/
example : (valueLaw rb).real (Ici 2) ≠ (valueLaw r₀).real (Ici 2) := by
  obtain ⟨-, h0, h1, -⟩ := step_numbers
  rw [h0, h1]; norm_num

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQTopAtom.diminishTop_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diminishTop_data

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQTopAtom.topOdds_eq_zero_of_residual_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms topOdds_eq_zero_of_residual_eq_zero

end MathlibExtTest.GameTheory.MechanismDesign.JQDiminishTop
