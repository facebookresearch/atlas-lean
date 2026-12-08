/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLawUpper
import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A one-buyer sale at an atom under the ex ante upper bound

One buyer whose value is `3` almost surely: a law with an atom, regular by `isRegular_dirac`. -/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

private noncomputable abbrev ν : Fin 1 → Measure ℝ := fun _ => Measure.dirac 3
private noncomputable abbrev μ := Measure.pi ν
private noncomputable def alloc (t : Fin 1 → ℝ) (_ : Fin 1) : ℝ := if 3 ≤ t 0 then 1 else 0
private noncomputable def pay (t : Fin 1 → ℝ) (i : Fin 1) : ℝ := 3 * alloc t i

private lemma hnn (i : Fin 1) : ν i (Iio 0) = 0 := by
  simp [ν, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator]

private lemma cap (r : ℝ) : (∫ v, anonymousReceipt r v ∂μ) ≤ 3 := by
  rw [expectedAnonymousRevenue_eq, Finset.univ_unique, Finset.prod_singleton]
  by_cases h : (3 : ℝ) < r
  · simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, h]
  · simpa [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, h]
      using le_of_not_gt h

example : (∫ v, anonymousReceipt 3 v ∂μ) = 3 := by
  rw [expectedAnonymousRevenue_eq]
  norm_num [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

/-! ### Quantile prices of a point mass -/

private lemma accD (c v : ℝ) : acceptProb (Measure.dirac c) v = if v ≤ c then 1 else 0 := by
  simp only [acceptProb, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
    Set.indicator, mem_Ici]
  split_ifs <;> simp

private lemma quantileD (c : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice (Measure.dirac c) q = c := by
  have h : {v | q ≤ acceptProb (Measure.dirac c) v} = Iic c := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, accD]
    split_ifs with hv
    · simp [hv, hq1]
    · simp only [hv, iff_false, not_le]; exact hq0
  rw [quantilePrice, h, csSup_Iic]

private lemma acc3 (v : ℝ) : acceptProb (Measure.dirac (3 : ℝ)) v = if v ≤ 3 then 1 else 0 :=
  accD 3 v

private lemma quantile3 {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice (Measure.dirac (3 : ℝ)) q = 3 :=
  quantileD 3 hq0 hq1

-- The zero quantile: the price is `0`, here and, by the same theorem, for the law at `-1`.
example : quantilePrice (ν 0) 0 = 0 := quantilePrice_eq_zero_of_nonpos le_rfl
example : quantilePrice (Measure.dirac (-1 : ℝ)) (-2) = 0 :=
  quantilePrice_eq_zero_of_nonpos (by norm_num)
example : revenueCurve (ν 0) 0 = 0 := by simp [revenueCurve]

-- For a measure that is not a probability law, `acceptProb` is a tail mass, not a probability:
-- for `2 • δ₃` it is `2` at the price `3`, and the price of quantile `2` is `3`.
private lemma accTwo (v : ℝ) :
    acceptProb ((2 : ENNReal) • Measure.dirac (3 : ℝ)) v = if v ≤ 3 then 2 else 0 := by
  simp only [acceptProb, measureReal_def, smul_apply,
    Measure.dirac_apply' _ measurableSet_Ici, Set.indicator, mem_Ici, smul_eq_mul]
  split_ifs <;> simp
example : acceptProb ((2 : ENNReal) • Measure.dirac (3 : ℝ)) 3 = 2 := by rw [accTwo]; norm_num
example : quantilePrice ((2 : ENNReal) • Measure.dirac (3 : ℝ)) 2 = 3 := by
  have h : {v | (2 : ℝ) ≤ acceptProb ((2 : ENNReal) • Measure.dirac (3 : ℝ)) v} = Iic 3 := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, accTwo]
    split_ifs with hv <;> simp [hv]
  rw [quantilePrice, h, csSup_Iic]

-- An infinite tail mass is totalized to `0`: for `∞ • δ₃` no price has tail mass at least `1`,
-- so the price of quantile `1` is `sSup ∅ = 0`.
example : quantilePrice ((⊤ : ENNReal) • Measure.dirac (3 : ℝ)) 1 = 0 := by
  have h : {v | (1 : ℝ) ≤ acceptProb ((⊤ : ENNReal) • Measure.dirac (3 : ℝ)) v} = ∅ := by
    ext v
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, acceptProb,
      measureReal_def, smul_apply, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator, mem_Ici, smul_eq_mul]
    split_ifs <;> simp
  rw [quantilePrice, h, Real.sSup_empty]

-- A wrong reading of the zero quantile as the top of the atom fails.
example : quantilePrice (ν 0) 0 ≠ 3 := by
  rw [quantilePrice_eq_zero_of_nonpos le_rfl]; norm_num

-- Inside the jump the price is the atom: `P(1/2) = P(1) = 3`, and `R(1) = 3`.
example : quantilePrice (ν 0) (1 / 2) = 3 := quantile3 (by norm_num) (by norm_num)
example : revenueCurve (ν 0) 1 = 3 := by
  rw [revenueCurve, quantile3 one_pos le_rfl]; norm_num

-- The support hypothesis matters: for the law at `-1`, `P(1) = -1 < 0`.
example : quantilePrice (Measure.dirac (-1 : ℝ)) 1 = -1 := quantileD (-1) one_pos le_rfl

/-! ### A zero top: the law at `0` -/

private lemma hnn0 : (Measure.dirac (0 : ℝ)) (Iio 0) = 0 := by
  simp [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator]

-- At `q = 1/2` the quantile price of the law at `0` is `0`. The triangular sale formula with
-- top `0` is `0` at every positive price, and so is the law's acceptance probability; the
-- domination holds as `0 ≤ 0`. No point mass `1/2` at a positive top is involved.
example : quantilePrice (Measure.dirac (0 : ℝ)) (1 / 2) = 0 :=
  quantileD 0 (by norm_num) (by norm_num)
example {p : ℝ} (hp : 0 < p) :
    triSale (quantilePrice (Measure.dirac (0 : ℝ)) (1 / 2)) (1 / 2) p = 0 ∧
      acceptProb (Measure.dirac (0 : ℝ)) p = 0 := by
  rw [quantileD 0 (by norm_num) (by norm_num), accD]
  exact ⟨by simp [triSale, hp], by simp [not_le.2 hp]⟩
example {p : ℝ} (hp : 0 < p) :
    triSale (quantilePrice (Measure.dirac (0 : ℝ)) (1 / 2)) (1 / 2) p ≤
      acceptProb (Measure.dirac (0 : ℝ)) p :=
  triSale_le_acceptProb hnn0 (isRegular_dirac 0) (by norm_num) hp

-- Reading the zero top as a sale of probability `1/2` at the price `1` is false.
example : triSale (quantilePrice (Measure.dirac (0 : ℝ)) (1 / 2)) (1 / 2) 1 ≠ 1 / 2 := by
  rw [quantileD 0 (by norm_num) (by norm_num)]; norm_num [triSale]

/-! ### The inclusive top -/

-- At the price `3 = P(1/2)` the triangle `Tri(3, 1/2)`, whose point mass `1/2` sits at `3`, buys
-- with probability `1/2`; the law accepts with probability `1`.
example : triSale (quantilePrice (ν 0) (1 / 2)) (1 / 2) 3 = 1 / 2 := by
  rw [quantile3 (by norm_num) (by norm_num)]; norm_num [triSale]
example : acceptProb (ν 0) 3 = 1 := by rw [acc3]; norm_num
example : triSale (quantilePrice (ν 0) (1 / 2)) (1 / 2) 3 ≤ acceptProb (ν 0) 3 :=
  triSale_le_acceptProb (hnn 0) (isRegular_dirac 3) (by norm_num) (by norm_num)

-- With a strict upper tail the domination fails at the top: `ν (3, ∞) = 0 < 1/2`.
example : ¬ triSale (quantilePrice (ν 0) (1 / 2)) (1 / 2) 3 ≤ (ν 0).real (Ioi 3) := by
  rw [quantile3 (by norm_num) (by norm_num)]
  simp [triSale, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator]
  norm_num

example : exAnteRevenue (fun i => revenueCurve (ν i)) ≤ alaeiRho * 3 :=
  exAnteRevenue_revenueCurve_le_alaeiRho_mul ν hnn (fun _ => isRegular_dirac 3) fun r _ => cap r

-- The ex ante revenue recovers the sale of `3`: the feasible point `q = 1` reaches it, so
-- `3 ≤ EAR ≤ ρ · 3`.
example : 3 ≤ exAnteRevenue (fun i => revenueCurve (ν i)) := by
  have hbdd : BddAbove (exAnteValues fun i => revenueCurve (ν i)) := by
    refine ⟨alaeiRho * 3, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact sum_revenueCurve_le_alaeiRho_mul ν hnn (fun _ => isRegular_dirac 3)
      (fun r _ => cap r) hq
  have hq : IsExAnteFeasible (fun _ : Fin 1 => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
  have := sum_le_exAnteRevenue hbdd hq
  simpa [revenueCurve, quantile3 one_pos le_rfl] using this

private lemma hm (i : Fin 1) : Measurable fun t => alloc t i :=
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
    measurable_const measurable_const

private lemma ha (i : Fin 1) (s : ℝ) : interimAlloc μ alloc i s = if 3 ≤ s then 1 else 0 := by
  obtain rfl := Subsingleton.elim i 0
  simp [interimAlloc, alloc]

private lemma hpay (i : Fin 1) (s : ℝ) :
    interimPayment μ pay i s = 3 * (if 3 ≤ s then 1 else 0) := by
  obtain rfl := Subsingleton.elim i 0
  simp [interimPayment, pay, alloc]

private lemma payBound (t : Fin 1 → ℝ) (i : Fin 1) : |pay t i| ≤ 3 := by
  unfold pay alloc; split_ifs <;> norm_num

example : (∫ t, ∑ i, pay t i ∂μ) ≤ alaeiRho * 3 := by
  have hxm : ∀ i, Measurable fun t => pay t i := fun i => measurable_const.mul (hm i)
  apply integral_sum_payment_le_alaeiRho_mul_law_of_slices ν hnn (fun _ => isRegular_dirac 3) hm
  · intro t i; unfold alloc; split_ifs <;> norm_num
  · intro t; simp [alloc]; split_ifs <;> norm_num
  · exact fun i => Integrable.of_bound (hxm i).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using payBound t i)
  · exact hasIntegrableReportSlices_of_bounded hxm payBound _
  · intro i b s _ t _; simp only [truthfulUtility, ha, hpay]; split_ifs <;> nlinarith
  · intro i; norm_num [truthfulUtility, ha, hpay]
  · exact fun r _ => cap r

-- The rule being bounded sells and takes 3, rather than satisfying the bound by collecting nothing.
example : (∫ t, ∑ i, pay t i ∂μ) = 3 := by
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have hm' : Measurable fun y : ℝ => 3 * (if 3 ≤ y then (1 : ℝ) else 0) :=
    measurable_const.mul (Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const)
  change ∫ t, (fun y : ℝ => 3 * (if 3 ≤ y then (1 : ℝ) else 0)) (t 0) ∂Measure.pi ν = 3
  rw [integral_comp_eval (μ := ν) hm'.aestronglyMeasurable, show ν 0 = Measure.dirac 3 from rfl,
    integral_dirac]
  norm_num
