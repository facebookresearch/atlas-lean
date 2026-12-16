/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueBayes
import all MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Clients for the bound with truthfulness at almost every type.

**Point mass.** The value is `3` for sure; the mechanism posts the price `3`, except that the
report `2` gets nothing and pays `1`. Type `3` is truthful against every report and individually
rational, so the hypotheses hold at almost every type. Type `2`, a null type, has utility `-1`
(`not_individuallyRational_two`) and gains by reporting `0`, so the mechanism is not incentive
compatible on `[0, ∞)` (`not_isIncentiveCompatibleOn`). The bound gives `3 ≤ 3`, tight. Here
`r₀ = R 0 = 0`, so this example does not separate the right limit from the assigned value.

**Equal-revenue law.** For the Pareto value `1/U`, with `U` uniform on `(0, 1]`, the curve is
`1` on `(0, 1]`, its right slope is zero on `(0, 1)`, and its right limit `1` differs from
`R 0 = 0`. Posting price `2` sells ties, is truthful against every nonnegative report, and earns
`1`. The cap-one bound is tight. Substituting the assigned endpoint would give `1 ≤ 0`. -/

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBayes

/-! ### The point mass at `3` -/

noncomputable abbrev δ3 : Measure ℝ := Measure.dirac 3

theorem acceptProb_δ3 (p : ℝ) : acceptProb δ3 p = if p ≤ 3 then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : p ≤ 3 <;> simp [h, Set.indicator]

theorem δ3_Iio_zero : δ3 (Iio 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp [Set.indicator]

theorem quantilePrice_δ3 {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : quantilePrice δ3 q = 3 := by
  have hset : {v | q ≤ acceptProb δ3 v} = Iic 3 := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_δ3]
    by_cases h : v ≤ 3
    · simp [h, hq.2]
    · simp only [h, iff_false, ite_false, not_le]
      exact hq.1
  rw [quantilePrice, hset, csSup_Iic]

theorem revenueCurve_δ3 {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve δ3 q = 3 * q := by
  rw [revenueCurve, quantilePrice_δ3 hq, mul_comm]

theorem isRegular_δ3 : IsRegular δ3 := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  rw [revenueCurve_δ3 hx, revenueCurve_δ3 hy, revenueCurve_δ3 hz]
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

theorem rightSlope_δ3 {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    rightSlope (revenueCurve δ3) q = 3 := by
  have hev : revenueCurve δ3 =ᶠ[𝓝[Ioi q] q] fun x => 3 * x := by
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact revenueCurve_δ3 ⟨hq.1.trans hx.1, hx.2.le⟩
  have hd : HasDerivWithinAt (revenueCurve δ3) 3 (Ioi q) q := by
    have h1 : HasDerivWithinAt (fun x : ℝ => 3 * x) 3 (Ioi q) q := by
      simpa using (hasDerivWithinAt_id q (Ioi q)).const_mul (3 : ℝ)
    exact h1.congr_of_eventuallyEq hev (revenueCurve_δ3 ⟨hq.1, hq.2.le⟩)
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi q)

theorem limitAtZero_δ3 : limitAtZero (revenueCurve δ3) = 0 := by
  have hint : ∫ q in (0 : ℝ)..(1 / 2), rightSlope (revenueCurve δ3) q = 3 / 2 := by
    have : ∫ q in (0 : ℝ)..(1 / 2), rightSlope (revenueCurve δ3) q =
        ∫ q in (0 : ℝ)..(1 / 2), (3 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 / 2 : ℝ))]
        with q hq12 hq
      rw [uIoc_of_le (by norm_num)] at hq
      exact rightSlope_δ3 ⟨hq.1, by linarith [lt_of_le_of_ne hq.2 hq12]⟩
    rw [this, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [limitAtZero, hint, revenueCurve_δ3 ⟨by norm_num, by norm_num⟩]; norm_num

/-- The virtual-revenue value of an allocation that is `1` at the price `3`. -/
theorem virtualRevenue_δ3 {Q : ℝ → ℝ} (hQ3 : Q 3 = 1) :
    limitAtZero (revenueCurve δ3) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) = 3 := by
  have hae : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) = 3 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with q hq1 hq
    rw [rightSlope_δ3 ⟨hq.1, lt_of_le_of_ne hq.2 hq1⟩, quantilePrice_δ3 hq, hQ3, mul_one]
  rw [integral_congr_ae hae, limitAtZero_δ3]
  simp

theorem integral_δ3 {f : ℝ → ℝ} : ∫ t, f t ∂δ3 = f 3 := integral_dirac f 3

/-! ### The mechanism -/

noncomputable def Q (t : ℝ) : ℝ := if t = 2 then 0 else if 3 ≤ t then 1 else 0
noncomputable def P (t : ℝ) : ℝ := if t = 2 then 1 else if 3 ≤ t then 3 else 0

theorem not_individuallyRational_two : ¬ 0 ≤ truthfulUtility Q P 2 := by
  simp [truthfulUtility, Q, P]

theorem not_isIncentiveCompatibleOn : ¬ ∀ b, IsIncentiveCompatibleOn Q P 0 b := by
  intro h
  have := h 2 0 ⟨le_rfl, by norm_num⟩ 2 ⟨by norm_num, le_rfl⟩
  norm_num [truthfulUtility, Q, P] at this

theorem ae_δ3 {p : ℝ → Prop} (h : p 3) : ∀ᵐ t ∂δ3, p t := by
  rw [ae_dirac_eq]; exact h

theorem hIC3 : ∀ s, 0 ≤ s → (3 : ℝ) * Q s - P s ≤ truthfulUtility Q P 3 := by
  intro s _
  simp only [truthfulUtility, Q, P]
  norm_num
  split_ifs <;> norm_num

theorem hP : Integrable P δ3 := integrable_dirac (by simp)

theorem revenue : ∫ t, P t ∂δ3 = 3 := by rw [integral_δ3]; norm_num [P]

/-- The Bayesian version on this mechanism, and the value of its bound: tight. -/
example : ∫ t, P t ∂δ3 ≤ limitAtZero (revenueCurve δ3) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) ∧
    ∫ t, P t ∂δ3 = limitAtZero (revenueCurve δ3) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) := by
  refine ⟨integral_payment_le_virtualRevenue_ae δ3_Iio_zero isRegular_δ3 (ae_δ3 hIC3)
    (ae_δ3 (by norm_num [Q])) (ae_δ3 (by norm_num [truthfulUtility, Q, P])) hP zero_le_one
    (ae_δ3 (by norm_num [Q])), ?_⟩
  rw [revenue, virtualRevenue_δ3 (by norm_num [Q])]

/-! ### Boundary: carrier pairs versus every report

The carrier mechanism of the support client (allocation `1` at every report, price `3` only at the
report `3`) is truthful on the pair `(3, 3)`, but type `3`, which carries all the mass, gains by
reporting `0`. The hypothesis of `integral_payment_le_virtualRevenue_ae`, truthfulness at almost
every type against every report `s ≥ 0`, fails for it; the carrier version is the one that
applies. -/

noncomputable def Qc (_ : ℝ) : ℝ := 1
noncomputable def Pc (t : ℝ) : ℝ := if t = 3 then 3 else 0

example : (∀ s ∈ ({3} : Set ℝ), ∀ t ∈ ({3} : Set ℝ), t * Qc s - Pc s ≤ truthfulUtility Qc Pc t) ∧
    ¬ (∀ᵐ t ∂δ3, ∀ s, 0 ≤ s → t * Qc s - Pc s ≤ truthfulUtility Qc Pc t) := by
  refine ⟨by rintro s rfl t rfl; simp [truthfulUtility], fun h => ?_⟩
  rw [ae_dirac_eq] at h
  have h0 := (Filter.eventually_pure.1 h) 0 le_rfl
  norm_num [truthfulUtility, Qc, Pc] at h0

/-! ### The equal-revenue law and the posted price `2`

The law and its curve are those of the test of the single-agent bound. -/

open MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound
  (pareto isRegular_pareto pareto_Iio_zero revenueCurve_pareto rightSlope_pareto_ae
    limitAtZero_pareto Q2 P2 revenue_P2 hP2)

/-- Truthful against every nonnegative report, at every type. -/
theorem hIC_every : ∀ t : ℝ, ∀ s, 0 ≤ s → t * Q2 s - P2 s ≤ truthfulUtility Q2 P2 t := by
  intro t s _
  simp only [truthfulUtility, Q2, P2]
  split_ifs <;> linarith

theorem hIR_every : ∀ t : ℝ, 0 ≤ truthfulUtility Q2 P2 t := by
  intro t; simp only [truthfulUtility, Q2, P2]; split_ifs <;> linarith

/-- The assigned endpoint value of the curve is `0`. -/
theorem revenueCurve_pareto_zero : revenueCurve pareto 0 = 0 := by simp [revenueCurve]

/-- `r₀ = 1` is the limit of `R` from the right at `0`, while `R 0 = 0`. -/
theorem tendsto_revenueCurve_pareto : Tendsto (revenueCurve pareto) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_limitAtZero isRegular_pareto fun x hx => by rw [revenueCurve_pareto hx]; norm_num
  rwa [limitAtZero_pareto] at h

/-- The slope term vanishes. -/
theorem slopeTerm_P2 :
    ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve pareto) q * Q2 (quantilePrice pareto q) = 0 :=
  integral_eq_zero_of_ae (by
    filter_upwards [rightSlope_pareto_ae] with q hq
    rw [hq, zero_mul]; rfl)

/-- **The equal-revenue client.** The bound holds with value `r₀ · 1 + 0 = 1`, equal to the
revenue, although `R 0 = 0`. -/
theorem equalRevenue_bound :
    ∫ t, P2 t ∂pareto ≤ limitAtZero (revenueCurve pareto) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve pareto) q * Q2 (quantilePrice pareto q) ∧
    ∫ t, P2 t ∂pareto = 1 ∧ limitAtZero (revenueCurve pareto) = 1 ∧
    revenueCurve pareto 0 = 0 ∧
    limitAtZero (revenueCurve pareto) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve pareto) q * Q2 (quantilePrice pareto q) = 1 :=
  ⟨integral_payment_le_virtualRevenue_ae pareto_Iio_zero isRegular_pareto (ae_of_all _ hIC_every)
    (ae_of_all _ fun t => by unfold Q2; split_ifs <;> norm_num) (ae_of_all _ hIR_every) hP2
    zero_le_one (ae_of_all _ fun t => by unfold Q2; split_ifs <;> norm_num),
    revenue_P2, limitAtZero_pareto, revenueCurve_pareto_zero,
    by rw [limitAtZero_pareto, slopeTerm_P2]; norm_num⟩

/-- **The assigned endpoint is wrong.** With `R 0` in place of `r₀` the bound would read
`1 ≤ 0`. -/
theorem not_assigned_endpoint : ¬ (∫ t, P2 t ∂pareto ≤ revenueCurve pareto 0 * 1 +
    ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve pareto) q * Q2 (quantilePrice pareto q)) := by
  rw [revenue_P2, revenueCurve_pareto_zero, slopeTerm_P2]; norm_num

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_virtualRevenue_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_payment_le_virtualRevenue_ae

end MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBayes
