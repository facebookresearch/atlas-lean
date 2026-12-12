/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishLink
import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.DilatedSegment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for the single-buyer DIMINISH step, `selectTop`, and Lemma 20 (E1) link

* Preprocessing cap: `capCurve id 2 1 (1/2) = 1/4` and `dilateCurve_eq_capCurve` below cutoff.
* `selectTop` edge case: for `Y(p) = p`, `d = 1`, `v = 1`, `U = 2`, the supremum is `2` even
  though `2 ∉ [1, 2)`.
* Concrete DIMINISH sale update: for `r(q) = min (4 * q) (2 * (1 - q))` (`r(0) = 0`, `λ = 2`,
  `v = 2`, `U = 4`) and step `D = Real.log 2`, the old selling quantile at `p = 2` is `1/2` and
  `sellQuantile (diminishCurve r (Real.log 2) 4) 2 = 1/5`.
* Standard-axiom verification across all seven modules.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishLink

open Set
open MathlibExt.GameTheory.MechanismDesign
open RevenueCurveLaw JQDiscreteContinuum

private theorem capCurve_id_half :
    capCurve (fun q : ℝ => q) 2 1 (1 / 2) = 1 / 4 := by
  unfold capCurve
  norm_num

private theorem dilateCurve_id_eq_capCurve :
    dilateCurve (fun q : ℝ => q) 2 1 (1 / 2) (1 / 4) = capCurve (fun q : ℝ => q) 2 1 (1 / 4) :=
  dilateCurve_eq_capCurve (by norm_num) (concaveOn_id (convex_Icc 0 1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `selectTop` boundary test: `selectTop (fun p => p) 1 1 2 = 2`. -/
private theorem selectTop_id_boundary : selectTop (fun p : ℝ => p) 1 1 2 = 2 := by
  unfold selectTop
  set S := {p ∈ Ico (1 : ℝ) 2 | 1 < 1 * (1 + p / p)}
  have hS : S = Ico (1 : ℝ) 2 := by
    ext p
    simp only [S, mem_ofPred_eq, mem_Ico, and_iff_left_iff_imp]
    intro hp
    have hp0 : p ≠ 0 := by linarith [hp.1]
    rw [div_self hp0]; norm_num
  rw [hS]
  refine le_antisymm (csSup_le ⟨1, by norm_num, by norm_num⟩ fun _ hx => hx.2.le) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set x := max (1 : ℝ) (2 - ε / 2)
  have hx : x ∈ Ico (1 : ℝ) 2 := ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩
  have hle : x ≤ sSup (Ico (1 : ℝ) 2) := le_csSup ⟨2, fun _ h => h.2.le⟩ hx
  linarith [le_max_right (1 : ℝ) (2 - ε / 2)]

/-! ### Concrete DIMINISH step on `r(q) = min (4 * q) (2 * (1 - q))` -/

private noncomputable def triCurve (q : ℝ) : ℝ := min (4 * q) (2 * (1 - q))

private theorem triCurve_concave : ConcaveOn ℝ (Icc 0 1) triCurve := by
  have h1 : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => (4 : ℝ) * q) :=
    (LinearMap.mulLeft ℝ (4 : ℝ)).concaveOn (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => (-2 : ℝ) * q + 2) :=
    ((LinearMap.mulLeft ℝ (-2 : ℝ)).concaveOn (convex_Icc 0 1)).add_const 2
  refine (h1.inf h2).congr fun q _ => ?_
  change min (4 * q) (-2 * q + 2) = min (4 * q) (2 * (1 - q))
  congr 1; ring

private theorem triCurve_cont : ContinuousOn triCurve (Icc 0 1) := by
  unfold triCurve; fun_prop

private theorem triCurve_zero : triCurve 0 = 0 := by norm_num [triCurve]

private theorem triCurve_sellQuantile {p : ℝ} (hp0 : 0 < p) (hp4 : p < 4) :
    sellQuantile triCurve p = 2 / (p + 2) := by
  have hden : 0 < p + 2 := by linarith
  have hq0 : 0 ≤ 2 / (p + 2) := by positivity
  have hq1 : 2 / (p + 2) ≤ 1 := by rw [div_le_one hden]; linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_sellSet triCurve_zero.ge p⟩ fun q hq => ?_
    have h2 : p * q ≤ 2 * (1 - q) := hq.2.trans (min_le_right _ _)
    rw [le_div_iff₀ hden]; linarith
  · refine le_csSup (bddAbove_sellSet p) ⟨⟨hq0, hq1⟩, ?_⟩
    unfold triCurve
    refine le_min ?_ ?_
    · nlinarith [hq0]
    · have : p * (2 / (p + 2)) = 2 * (1 - 2 / (p + 2)) := by field_simp; ring
      linarith

private theorem triCurve_odds {p : ℝ} (hp0 : 0 < p) (hp4 : p < 4) :
    OddsCurve.odds triCurve p = p / 2 := by
  have hsq := triCurve_sellQuantile hp0 hp4
  have hpos : 0 < sellQuantile triCurve p := by rw [hsq]; positivity
  rw [OddsCurve.odds_eq triCurve_concave triCurve_cont triCurve_zero.ge hpos, hsq]
  have hp2 : p + 2 ≠ 0 := by linarith
  field_simp [hp2]; ring

/-- Concrete old/new sale probabilities under `diminishCurve` at `p = 2`, `D = log 2`, `U = 4`:
old selling quantile is `1/2`, diminished selling quantile is `1/5`. -/
private theorem diminishCurve_triCurve_two :
    sellQuantile triCurve 2 = 1 / 2 ∧
      sellQuantile (diminishCurve triCurve (Real.log 2) 4) 2 = 1 / 5 := by
  have hold : sellQuantile triCurve 2 = 1 / 2 := by
    rw [triCurve_sellQuantile (by norm_num) (by norm_num)]; norm_num
  refine ⟨hold, ?_⟩
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hF : ∀ p ∈ Ioo (0 : ℝ) 4, (valueLaw triCurve).real (Iio p) < 1 := by
    intro p hp
    rw [valueLaw_real_Iio triCurve_concave triCurve_cont triCurve_zero.ge,
      triCurve_sellQuantile hp.1 hp.2]
    have : 0 < 2 / (p + 2) := div_pos (by norm_num) (by linarith [hp.1])
    linarith
  have hnew := sellQuantile_diminishCurve (r := triCurve) (lam := 2) (v := 2) (U := 4)
    (D := Real.log 2) triCurve_concave triCurve_cont triCurve_zero (by norm_num) (by norm_num)
    (by norm_num) (by rw [hexp]; norm_num) hF
    (fun p hp => triCurve_odds hp.1 (by linarith [hp.2]))
    (fun p hp => by rw [hexp, triCurve_odds hp.1 hp.2]; linarith [hp.1])
    (Real.log_nonneg (by norm_num)) (by rw [hold]; norm_num)
    (p := 2) ⟨le_rfl, by norm_num⟩
  rw [hold, hexp] at hnew
  linarith

#print axioms concaveOn_capCurve
#print axioms dilateCurve_eq_capCurve
#print axioms oddsData_diminish
#print axioms sellQuantile_diminishCurve
#print axioms hlink_diminishCurve
#print axioms lemma20_E1_step_lower

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishLink
