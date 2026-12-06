/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminishMonotone
import MathlibExt.GameTheory.MechanismDesign.OddsCurve.Monopoly

/-! Tests for DIMINISH in odds coordinates.

* **Triangular law.** Below its top value `v` the triangular law `triLaw θ` with scale `r` has left
  CDF `p / (p + r)`, odds `p / r` and constant potential `log (1 + r)`. DIMINISH by
  `∆ < log (1 + r)` maps these CDF values to `p / (p + r̄)`, those of the scale
  `r̄ = e^{-∆} r - (1 - e^{-∆}) > 0`; the scale is positive exactly when `∆ < log (1 + r)`, and at
  `∆ = log (1 + r)` the value is `1`.
* **Equal-revenue odds.** The CDF `1 - 1 / p` on `p > 1` has odds `p - 1`, convex. the
convexity theorem applies
  on all of `(1, ∞)` exactly when `c ≤ d`, that is `∆ ≤ log 2`; for `c > d` the positivity
  condition fails at large prices.
* **The positivity condition cannot be dropped.** For the convex odds `p²` and `c = d = 1/2`, where
  the denominator is negative on `(1, 3)`, the image is not convex there.
* **Forward route on an actual law.** The odds `p²` on `(0, 1)` define a continuous concave curve
  (`OddsCurve.OddsData`, `curveOfOdds`), whose value law has left CDF `p² / (1 + p²)` and monopoly
  price `1` with quantile `1/2` (`OddsCurve.OddsData.curve_max_of_odds`). The public forward
  theorem `OddsCurve.odds_convexOn_Ioo` gives convex odds; with `c = d = 1/2` (`∆ = log 2`) the
  denominator `p/2 - p²/2` is positive on `(0, 1)`, the odds update makes the diminished odds
  `2 p² / (1 - p)` convex, and they define a new continuous concave curve whose left CDF
  `2 p² / (1 - p + 2 p²)` is the DIMINISH update of the old one at every `p ∈ (0, 1)`.
-/

open Real Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.JQTopAtom (topOdds)
open Filter Topology

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity

/-! ### The triangular law -/

/-- The left CDF of a triangular law below its top value. -/
theorem triLaw_cdf {θ : TriParam} {p : ℝ} (hp : 0 < p) (hpv : p ≤ θ.v) :
    (triLaw θ).real (Iio p) = p / (p + θ.r) := by
  rw [MeasureTheory.measureReal_def, triLaw_Iio_toReal θ hp, ite_eq_left hpv]
  field_simp

theorem triLaw_odds {θ : TriParam} {p : ℝ} (hp : 0 < p) :
    p / (p + θ.r) / (1 - p / (p + θ.r)) = p / θ.r := by
  have := θ.r_pos
  have h1 : p + θ.r ≠ 0 := by linarith
  rw [one_sub_div h1, add_sub_cancel_left, div_div_div_cancel_right₀ h1]

/-- The potential of a triangular law is `log (1 + r)` at every price `p ∈ (0, v]`. -/
theorem triLaw_potential {θ : TriParam} {p : ℝ} (hp : 0 < p) :
    pricingPotential (fun _ => p / (p + θ.r)) p = Real.log (1 + θ.r) := by
  have := θ.r_pos
  simp only [pricingPotential]
  congr 1
  field_simp
  ring

/-- The diminished scale `e^{-∆} r - (1 - e^{-∆})` is positive exactly when `∆ < log (1 + r)`. -/
theorem scale_pos_iff (θ : TriParam) (D : ℝ) :
    0 < Real.exp (-D) * θ.r - (1 - Real.exp (-D)) ↔ D < Real.log (1 + θ.r) := by
  have := θ.r_pos
  have h := topOdds_den_pos_iff (D := D) (p := θ.v) (F := θ.v / (θ.v + θ.r)) θ.v_pos
    (div_pos θ.v_pos (by linarith [θ.v_pos])) (by rw [div_lt_one (by linarith [θ.v_pos])]; linarith)
  rw [triLaw_odds θ.v_pos, triLaw_potential θ.v_pos] at h
  rw [← h]
  have hv := θ.v_pos
  constructor
  · intro h0
    have : Real.exp (-D) * θ.v - (1 - Real.exp (-D)) * (θ.v / θ.r) =
        θ.v / θ.r * (Real.exp (-D) * θ.r - (1 - Real.exp (-D))) := by field_simp
    rw [this]; positivity
  · intro h0
    have : Real.exp (-D) * θ.v - (1 - Real.exp (-D)) * (θ.v / θ.r) =
        θ.v / θ.r * (Real.exp (-D) * θ.r - (1 - Real.exp (-D))) := by field_simp
    rw [this] at h0
    exact (mul_pos_iff_of_pos_left (div_pos hv θ.r_pos)).1 h0

/-- **DIMINISH maps a triangular law to a triangular law below the top value.** For
`∆ < log (1 + r)` and `p ∈ (0, v]`, the diminished CDF value of `triLaw θ` at `p` is
`p / (p + r̄)` with `r̄ = e^{-∆} r - (1 - e^{-∆}) > 0`. -/
theorem diminishCDF_triLaw {θ : TriParam} {D p : ℝ} (hD : D < Real.log (1 + θ.r)) (hp : 0 < p)
    (hpv : p ≤ θ.v) :
    diminishCDF D p ((triLaw θ).real (Iio p)) =
      p / (p + (Real.exp (-D) * θ.r - (1 - Real.exp (-D)))) := by
  have hr := θ.r_pos
  have hs := (scale_pos_iff θ D).2 hD
  rw [triLaw_cdf hp hpv, diminishCDF]
  have hd := Real.exp_pos (-D)
  generalize Real.exp (-D) = d at *
  have h1 : 0 < p + (d * θ.r - (1 - d)) := by linarith
  have h2 : 0 < p + θ.r := by linarith
  rw [div_eq_div_iff (by
      have : p * d + (p - 1) * (p / (p + θ.r)) * (1 - d) =
          p * (p + (d * θ.r - (1 - d))) / (p + θ.r) := by field_simp; ring
      rw [this]; positivity) h1.ne']
  field_simp
  ring

/-- At `∆ = log (1 + r)` the whole potential is removed and the value is `1`. -/
theorem diminishCDF_triLaw_full {θ : TriParam} {p : ℝ} (hp : 0 < p) (hpv : p ≤ θ.v) :
    diminishCDF (Real.log (1 + θ.r)) p ((triLaw θ).real (Iio p)) = 1 := by
  have hr := θ.r_pos
  rw [triLaw_cdf hp hpv]
  exact eq_one_of_eq_pricingPotential (F := fun _ => p / (p + θ.r))
    (F' := fun _ => diminishCDF (Real.log (1 + θ.r)) p (p / (p + θ.r))) hp
    (div_pos hp (by linarith)) (by rw [div_le_one (by linarith)]; linarith)
    (triLaw_potential hp).symm rfl

-- Worked case: `r = 1`, so the potential is `log 2`. DIMINISH by `log (4/3)` (so `e^{-∆} = 3/4`)
-- gives the scale `3/4 - 1/4 = 1/2`: at `p = 1` the value `1/2` becomes `2/3`.
example {θ : TriParam} (hr : θ.r = 1) (hv : 1 ≤ θ.v) :
    (triLaw θ).real (Iio 1) = 1 / 2 ∧ diminishCDF (Real.log (4 / 3)) 1 ((triLaw θ).real (Iio 1)) =
      2 / 3 := by
  have hD : Real.log (4 / 3) < Real.log (1 + θ.r) := by
    rw [hr]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have he : Real.exp (-Real.log (4 / 3)) = 3 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨by rw [triLaw_cdf one_pos hv, hr]; norm_num, ?_⟩
  rw [diminishCDF_triLaw hD one_pos hv, he, hr]
  norm_num

-- Negative control: at `∆ = log (1 + r)` the scale is `0`, not positive.
example (θ : TriParam) :
    ¬ 0 < Real.exp (-Real.log (1 + θ.r)) * θ.r - (1 - Real.exp (-Real.log (1 + θ.r))) := by
  rw [scale_pos_iff]
  exact lt_irrefl _

/-! ### Equal-revenue odds -/

/-- The equal-revenue CDF `1 - 1 / p` has odds `p - 1` for `p > 1`. -/
theorem equalRevenue_odds {p : ℝ} (hp : 1 < p) : (1 - 1 / p) / (1 - (1 - 1 / p)) = p - 1 := by
  have : 0 < p := by linarith
  field_simp
  ring

/-- **Sharp range for the equal-revenue odds.** With `c + d = 1`, `c, d ≥ 0`, the positivity
denominator condition holds for the odds `p - 1` at every `p > 1` exactly when `c ≤ d`. -/
theorem equalRevenue_den_pos_iff {c d : ℝ} (hcd : c + d = 1) :
    (∀ p, 1 < p → 0 < d * p - c * (p - 1)) ↔ c ≤ d := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := h (c / (c - d) + 1) (by
      have : 0 < c / (c - d) := div_pos (by linarith) (by linarith)
      linarith)
    have e : d * (c / (c - d) + 1) - c * (c / (c - d) + 1 - 1) = d - c := by
      field_simp [show c - d ≠ 0 by linarith]
      ring
    linarith
  · intro h p hp
    nlinarith

/-- With `c ≤ d` the convexity theorem applies to the equal-revenue odds on `(1, ∞)`. -/
example {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) (hle : c ≤ d) :
    ConvexOn ℝ (Ioi 1) (fun p => topOdds c d p (p - 1)) :=
  convexOn_topOdds hc hd isOpen_Ioi (fun _ hp => lt_trans one_pos hp)
    (convexOn_id (convex_Ioi 1) |>.sub (concaveOn_const 1 (convex_Ioi 1)))
    ((equalRevenue_den_pos_iff hcd).2 hle)

-- `c ≤ d` is `∆ ≤ log 2`.
example (D : ℝ) : 1 - Real.exp (-D) ≤ Real.exp (-D) ↔ D ≤ Real.log 2 := by
  have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have key : 1 / 2 ≤ Real.exp (-D) ↔ Real.log (1 / 2) ≤ -D :=
    (Real.log_le_iff_le_exp (by norm_num)).symm
  rw [h2] at key
  constructor
  · intro h; have := key.1 (by linarith); linarith
  · intro h; have := key.2 (by linarith); linarith

/-! ### The positivity condition cannot be dropped -/

/-- For the convex odds `p²` with `c = d = 1/2`, the denominator `p/2 - p²/2` is negative on
`(1, 3)` and the image `2 p² / (1 - p)` is not convex there. -/
example : ¬ ConvexOn ℝ (Ioo 1 3) (fun p : ℝ => topOdds (1 / 2) (1 / 2) p (p ^ 2)) := by
  intro h
  have := h.2 (show (3 / 2 : ℝ) ∈ Ioo 1 3 by norm_num) (show (5 / 2 : ℝ) ∈ Ioo 1 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [topOdds, smul_eq_mul] at this
  norm_num at this

/-! ### The forward route on an actual law -/

/-- The convex odds `p²` on `(0, 1)` satisfy the hypotheses of the public construction. -/
theorem oddsData_sq : OddsCurve.OddsData 1 fun p : ℝ => p ^ 2 where
  pos := one_pos
  nonneg := fun p _ => sq_nonneg p
  mono := fun x hx _ _ hxy => pow_le_pow_left₀ hx.1.le hxy 2
  convex := (convexOn_pow 2).subset (fun _ hx => le_of_lt hx.1) (convex_Ioo 0 1)
  lim_zero := by
    have h : Tendsto (fun p : ℝ => p ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds

/-- The continuous concave revenue curve of the odds `p²` on `(0, 1)`. -/
noncomputable abbrev sqCurve : ℝ → ℝ := OddsCurve.curveOfOdds 1 fun p => p ^ 2

theorem sqCurve_cdf {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (RevenueCurveLaw.valueLaw sqCurve).real (Iio p) = p ^ 2 / (1 + p ^ 2) :=
  oddsData_sq.valueLaw_real_Iio_curve hp

/-- The public forward theorem on `sqCurve`: its odds are convex on `(0, 1)` and equal `p²`. -/
theorem odds_sqCurve :
    ConvexOn ℝ (Ioo 0 1) (OddsCurve.odds sqCurve) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, OddsCurve.odds sqCurve p = p ^ 2 := by
  have h := oddsData_sq
  have hF : ∀ p ∈ Ioo (0 : ℝ) 1, (RevenueCurveLaw.valueLaw sqCurve).real (Iio p) < 1 := by
    intro p hp
    rw [sqCurve_cdf hp, div_lt_one (by positivity)]
    linarith
  obtain ⟨hconv, -, hodds⟩ :=
    OddsCurve.odds_convexOn_Ioo h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge hF
  refine ⟨hconv, fun p hp => ?_⟩
  rw [hodds p hp, sqCurve_cdf hp]
  have : (0 : ℝ) < 1 + p ^ 2 := by positivity
  field_simp
  ring

-- Monopoly price of `sqCurve`: the top `1`, with quantile `1/2` and revenue `1/2`.
example : (∀ x ∈ Icc (0 : ℝ) 1, sqCurve x ≤ sqCurve (1 / 2)) ∧ sqCurve (1 / 2) = 1 / 2 := by
  have h := oddsData_sq.curve_max_of_odds (v := 1) ⟨one_pos, le_rfl⟩
    (fun p hp => by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (1 - p), hp.1])
    (fun _ => ((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds)
  norm_num at h
  exact ⟨fun x hx => h.1 x hx.1 hx.2, h.2⟩

/-- The diminished odds of `sqCurve` with `c = d = 1/2`. -/
noncomputable abbrev sqDim (p : ℝ) : ℝ := topOdds (1 / 2) (1 / 2) p (OddsCurve.odds sqCurve p)

theorem sqDim_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : sqDim p = 2 * p ^ 2 / (1 - p) := by
  have h1 : (0 : ℝ) < 1 - p := by linarith [hp.2]
  simp only [sqDim, topOdds, odds_sqCurve.2 p hp]
  have : 1 / 2 * p - 1 / 2 * p ^ 2 = p * (1 - p) / 2 := by ring
  rw [this]
  have := hp.1
  field_simp

/-- **Forward route through the convex odds update.** With `c = d = 1/2`, the diminished odds
of `sqCurve` are
convex on `(0, 1)` (from the public forward theorem and convexity of the odds update), satisfy
the hypotheses of the
public construction, and the left CDF of the resulting curve is the DIMINISH update, with
`∆ = log 2`, of the left CDF of `sqCurve` at every `p ∈ (0, 1)`. -/
theorem forward_sq :
    ConvexOn ℝ (Ioo 0 1) sqDim ∧ OddsCurve.OddsData 1 sqDim ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, (RevenueCurveLaw.valueLaw (OddsCurve.curveOfOdds 1 sqDim)).real (Iio p) =
        diminishCDF (Real.log 2) p ((RevenueCurveLaw.valueLaw sqCurve).real (Iio p)) := by
  have hconv : ConvexOn ℝ (Ioo 0 1) sqDim :=
    convexOn_topOdds (by norm_num) (by norm_num) isOpen_Ioo (fun _ hp => hp.1) odds_sqCurve.1
      (fun p hp => by
        rw [odds_sqCurve.2 p hp]
        nlinarith [hp.1, hp.2, mul_pos hp.1 (sub_pos.2 hp.2)])
  have hOD : OddsCurve.OddsData 1 sqDim := by
    refine ⟨one_pos, fun p hp => ?_, fun x hx y hy hxy => ?_, hconv, ?_⟩
    · rw [sqDim_eq hp]
      exact div_nonneg (by positivity) (by linarith [hp.2])
    · rw [sqDim_eq hx, sqDim_eq hy]
      exact div_le_div₀ (by positivity) (by nlinarith [hx.1]) (by linarith [hy.2])
        (by linarith)
    · have hc : ContinuousAt (fun p : ℝ => 2 * p ^ 2 / (1 - p)) 0 :=
        ((continuous_const.mul (continuous_pow 2)).continuousAt).div
          (continuous_const.sub continuous_id).continuousAt (by norm_num)
      have hlim : Tendsto (fun p : ℝ => 2 * p ^ 2 / (1 - p)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      exact (sqDim_eq hp).symm
  refine ⟨hconv, hOD, fun p hp => ?_⟩
  rw [hOD.valueLaw_real_Iio_curve hp, sqDim_eq hp, sqCurve_cdf hp, diminishCDF,
    Real.exp_neg, Real.exp_log (by norm_num)]
  have h1 : (0 : ℝ) < 1 - p := by linarith [hp.2]
  have h0 := hp.1
  have h2 : (0 : ℝ) < 1 - p + 2 * p ^ 2 := by nlinarith
  have hq : (0 : ℝ) < 1 + p ^ 2 := by positivity
  have e1 : 2 * p ^ 2 / (1 - p) / (1 + 2 * p ^ 2 / (1 - p)) = 2 * p ^ 2 / (1 - p + 2 * p ^ 2) := by
    rw [div_div, mul_add, mul_one, mul_div_cancel₀ _ h1.ne']
  have e2 : p * (p ^ 2 / (1 + p ^ 2)) /
      (p * 2⁻¹ + (p - 1) * (p ^ 2 / (1 + p ^ 2)) * (1 - 2⁻¹)) =
      2 * p ^ 2 / (1 - p + 2 * p ^ 2) := by
    rw [div_eq_div_iff (by
      have : p * 2⁻¹ + (p - 1) * (p ^ 2 / (1 + p ^ 2)) * (1 - 2⁻¹) =
          p * (1 - p + 2 * p ^ 2) / (2 * (1 + p ^ 2)) := by field_simp; ring
      rw [this]; positivity) h2.ne']
    field_simp
    ring
  rw [e1, e2]

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.convexOn_topOdds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms convexOn_topOdds

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.diminish_monopoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diminish_monopoly

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.topOdds_den_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms topOdds_den_pos_iff

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.odds_diminishCDF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms odds_diminishCDF

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity.0.MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity.diminishCDF_triLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diminishCDF_triLaw

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity.0.MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity.forward_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forward_sq

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity
