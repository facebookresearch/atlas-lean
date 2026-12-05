/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SingleAgent
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Program
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Revenue curves of continuous densities on compact intervals

A bidder's value has a continuous positive density `f` on `[a, b]` with `∫_a^b f = 1`. The
probability of a value above the price `v` is `S v = 1 - F v`, where `F v = ∫_a^v f`; `S` is a
continuous strictly decreasing bijection from `[a, b]` onto `[0, 1]`. Posting the price `v`
sells with probability `S v` and earns `v * S v`, so the *revenue curve* `R` is determined on
`[0, 1]` by `R (S v) = v * S v`, that is `R q = q F⁻¹(1 - q)` (Bulow and Roberts 1989, §III,
step 2, where `R` is total revenue as a function of the quantity `q` and its derivative is the
marginal revenue). The bidder is *regular* here when its revenue curve is concave on `[0, 1]`.
This is a weak form of the regular case of Bulow and Roberts (1989, §III), whose marginal
revenue is decreasing, and of Myerson's regularity (1981, §5), which asks that the virtual
valuation `v - (1 - F v) / f v`, the marginal revenue at `q = S v`, be strictly increasing in
`v`.

This is the class of distributions treated here: continuous, positive densities on compact
intervals. It has no atoms and no unbounded support, so it is a proper subclass of the regular
distributions of Alaei et al. (2019), whose worst cases, triangular instances, have atoms;
every theorem below is stated for this class only.

The definitions avoid choosing a quantile function: `IsDensityRevenueCurve f a b R` states the
defining identity, `densityRevenueCurve` is one such curve, and any two agree on `[0, 1]`
(`IsDensityRevenueCurve.eqOn`), so `IsRegularDensity` does not depend on the choice.

## Main results

* `IsDensityRevenueCurve`, `densityRevenueCurve`, `isDensityRevenueCurve_densityRevenueCurve`.
* `IsDensityRevenueCurve.eqOn`: uniqueness on `[0, 1]`.
* `IsDensityRevenueCurve.apply_zero`, `.apply_one`: `R 0 = 0` and `R 1 = a`.
* `IsRegularDensity` and `integral_payment_mul_density_le_revenueCurve`: a regular bidder's
  incentive-compatible, interim individually rational revenue is at most `R` at the ex ante
  sale probability.
* `uniform_isDensityRevenueCurve`, `uniform_isRegularDensity`: the uniform law on `[0, 1]` has
  revenue curve `q (1 - q)` and is regular.

## References

* S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs.
  anonymous pricing", *Games Econ. Behav.* 118 (2019), 494–510.
* J. Bulow and J. Roberts, "The simple economics of optimal auctions", *J. Political Econ.*
  97(5) (1989), 1060–1090, §III (revenue and marginal revenue curves, the regular case).
* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §5
  (regularity).
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

variable {f : ℝ → ℝ} {a b : ℝ}

/-- **Sale probability at a price.** `S v = 1 - ∫_a^v f`, the probability that a value with
density `f` on `[a, b]` exceeds `v`, for `v ∈ [a, b]`. -/
noncomputable def survival (f : ℝ → ℝ) (a v : ℝ) : ℝ := 1 - ∫ s in a..v, f s

/-- **Revenue curve of a density.** `R` is a revenue curve of the density `f` on `[a, b]` when
`R (S v) = v * S v` for every price `v ∈ [a, b]`. -/
def IsDensityRevenueCurve (f : ℝ → ℝ) (a b : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ v ∈ Icc a b, R (survival f a v) = v * survival f a v

/-- **Regularity.** The density's revenue curve is concave on `[0, 1]`. -/
def IsRegularDensity (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ R, IsDensityRevenueCurve f a b R ∧ ConcaveOn ℝ (Icc 0 1) R

section Survival

variable (hfc : ContinuousOn f (Icc a b)) (hfpos : ∀ t ∈ Icc a b, 0 < f t)
  (hf1 : ∫ t in a..b, f t = 1)
include hfc hfpos

/-- For a continuous positive density on `[a, b]`, the sale probability `S` is strictly
decreasing on `[a, b]`. -/
theorem survival_strictAntiOn : StrictAntiOn (survival f a) (Icc a b) := by
  intro x hx y hy hxy
  have hfxy : IntervalIntegrable f volume x y :=
    (hfc.mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy.le
  have hfax : IntervalIntegrable f volume a x :=
    (hfc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hpos : 0 < ∫ s in x..y, f s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hfxy
      (fun t ht => hfpos t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩) hxy
  have := intervalIntegral.integral_add_adjacent_intervals hfax hfxy
  unfold survival; linarith

/-- For a continuous positive density on `[a, b]`, distinct prices in `[a, b]` have distinct
sale probabilities. -/
theorem survival_injOn : InjOn (survival f a) (Icc a b) :=
  (survival_strictAntiOn hfc hfpos).injOn

omit hfpos in
/-- For a density continuous on `[a, b]` with `a < b`, the sale probability `S` is continuous on
`[a, b]`. -/
theorem continuousOn_survival (hab : a < b) : ContinuousOn (survival f a) (Icc a b) := by
  have := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn f (uIcc a b) by rw [uIcc_of_le hab.le]; exact hfc.integrableOn_Icc)
  rw [uIcc_of_le hab.le] at this
  exact continuousOn_const.sub this

include hf1 in
/-- For a continuous positive density on `[a, b]` with `∫_a^b f = 1` and `a < b`, every price in
`[a, b]` sells with probability in `[0, 1]`. -/
theorem survival_mem (hab : a < b) {v : ℝ} (hv : v ∈ Icc a b) : survival f a v ∈ Icc (0 : ℝ) 1 := by
  have hanti := (survival_strictAntiOn hfc hfpos).antitoneOn
  have h1 : survival f a a = 1 := by simp [survival]
  have h0 : survival f a b = 0 := by simp [survival, hf1]
  exact ⟨h0 ▸ hanti hv ⟨hab.le, le_rfl⟩ hv.2, h1 ▸ hanti ⟨le_rfl, hab.le⟩ hv hv.1⟩

omit hfpos in
include hf1 in
/-- **Every quantile is a sale probability.** `S` maps `[a, b]` onto `[0, 1]`. -/
theorem surjOn_survival (hab : a < b) : SurjOn (survival f a) (Icc a b) (Icc 0 1) := by
  have h1 : survival f a a = 1 := by simp [survival]
  have h0 : survival f a b = 0 := by simp [survival, hf1]
  intro q hq
  have := intermediate_value_Icc' hab.le (continuousOn_survival hfc hab)
  rw [h1, h0] at this
  exact this hq

end Survival

/-- **One revenue curve.** `q ↦ q * v q`, where `v q ∈ [a, b]` is a price with `S (v q) = q`
when one exists (`Function.invFunOn`). -/
noncomputable def densityRevenueCurve (f : ℝ → ℝ) (a b : ℝ) (q : ℝ) : ℝ :=
  q * Function.invFunOn (survival f a) (Icc a b) q

/-- For a continuous positive density on `[a, b]`, `densityRevenueCurve f a b` is a revenue
curve of `f`. -/
theorem isDensityRevenueCurve_densityRevenueCurve
    (hfc : ContinuousOn f (Icc a b)) (hfpos : ∀ t ∈ Icc a b, 0 < f t) :
    IsDensityRevenueCurve f a b (densityRevenueCurve f a b) := by
  intro v hv
  unfold densityRevenueCurve
  rw [(survival_injOn hfc hfpos).leftInvOn_invFunOn hv, mul_comm]

/-- **Uniqueness of the revenue curve.** Two revenue curves of the same density agree on
`[0, 1]`. -/
theorem IsDensityRevenueCurve.eqOn {R R' : ℝ → ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hf1 : ∫ t in a..b, f t = 1)
    (hR : IsDensityRevenueCurve f a b R)
    (hR' : IsDensityRevenueCurve f a b R') : EqOn R R' (Icc 0 1) := by
  intro q hq
  obtain ⟨v, hv, rfl⟩ := surjOn_survival hfc hf1 hab hq
  rw [hR v hv, hR' v hv]

/-- A revenue curve vanishes at quantile `0` (the price `b` never sells). -/
theorem IsDensityRevenueCurve.apply_zero {R : ℝ → ℝ} (hab : a < b)
    (hf1 : ∫ t in a..b, f t = 1) (hR : IsDensityRevenueCurve f a b R) : R 0 = 0 := by
  have := hR b ⟨hab.le, le_rfl⟩
  simp only [survival, hf1, sub_self, mul_zero] at this
  exact this

/-- At quantile `1` the revenue curve is the lowest value `a` (the price `a` always sells). -/
theorem IsDensityRevenueCurve.apply_one {R : ℝ → ℝ} (hab : a < b)
    (hR : IsDensityRevenueCurve f a b R) : R 1 = a := by
  have := hR a ⟨le_rfl, hab.le⟩
  simp only [survival, intervalIntegral.integral_same, sub_zero, mul_one] at this
  exact this

/-- **Single-bidder bound for a regular bidder.** For a regular density with revenue curve `R`
(concave on `[0, 1]`), every mechanism `(Q, P)` incentive compatible on `[a, b]` with
`0 ≤ Q ≤ 1` and `U a ≥ 0` earns at most `R` at its ex ante sale probability. -/
theorem integral_payment_mul_density_le_revenueCurve {Q P R : ℝ → ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfpos : ∀ t ∈ Icc a b, 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) (h : IsIncentiveCompatibleOn Q P a b)
    (hQ : ∀ t ∈ Icc a b, Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P a)
    (hR : IsDensityRevenueCurve f a b R) (hconc : ConcaveOn ℝ (Icc 0 1) R) :
    ∫ t in a..b, P t * f t ≤ R (∫ t in a..b, Q t * f t) :=
  integral_payment_mul_density_le_of_concave hab hfc hfpos hf1 h hQ hU hconc
    (hR.apply_zero hab hf1).ge fun v hv => (hR v hv).ge

/-! ### The uniform law on `[0, 1]` -/

/-- For the density `1` with lowest value `0`, `S v = 1 - v` for every `v`. -/
theorem uniform_survival {v : ℝ} : survival (fun _ => 1) 0 v = 1 - v := by
  simp [survival]

/-- **Revenue curve of the uniform law.** For the density `1` on `[0, 1]` the revenue curve is
`q ↦ q (1 - q)`. -/
theorem uniform_isDensityRevenueCurve :
    IsDensityRevenueCurve (fun _ => 1) 0 1 uniformRevenueCurve := by
  intro v _
  rw [uniform_survival, uniformRevenueCurve]; ring

/-- The uniform revenue curve `q ↦ q (1 - q)` is concave on `[0, 1]`. -/
theorem concaveOn_uniformRevenueCurve : ConcaveOn ℝ (Icc 0 1) uniformRevenueCurve := by
  have hsq : ConvexOn ℝ (Icc (0 : ℝ) 1) fun q : ℝ => q ^ 2 :=
    (convexOn_pow 2).subset Icc_subset_Ici_self (convex_Icc 0 1)
  have hid : ConcaveOn ℝ (Icc (0 : ℝ) 1) fun q : ℝ => q := concaveOn_id (convex_Icc 0 1)
  have := hid.sub hsq
  refine this.congr fun q _ => ?_
  simp [uniformRevenueCurve]; ring

/-- **The uniform law is regular.** -/
theorem uniform_isRegularDensity : IsRegularDensity (fun _ => 1) 0 1 :=
  ⟨_, uniform_isDensityRevenueCurve, concaveOn_uniformRevenueCurve⟩

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
