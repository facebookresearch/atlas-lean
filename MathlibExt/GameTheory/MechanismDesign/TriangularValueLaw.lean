/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.Topology.Order.LeftRightLim

@[expose] public section

/-! # Triangular value laws and their regularity

A triangular law `TRI(v, q)` (Alaei, Hartline, Niazadeh, Pountourakis and Yuan, §4) has CDF
`(1 - q) p / ((1 - q) p + v q)` on `[0, v)` and an atom of mass `q` at its top value `v`. We
parametrize it by `r = v q / (1 - q) > 0` (`TriParam`), so the CDF is `p / (p + r)` on `[0, v)`,
and build it as the Stieltjes measure of that CDF (`triLaw`).

* `triLaw_Iic`, `triLaw_Iio`: the CDF and its left limit;
* `acceptProb_triLaw`: the sale probability at price `p` is `r / (max p 0 + r)` up to `v` and
  `0` above;
* `revenueCurve_triLaw`: on `(0, 1]` the raw revenue curve is `q ↦ min (v q) (r (1 - q))`;
* `isRegular_triLaw`: triangular laws are regular in the raw sense of `IsRegular`, concavity of
  `revenueCurve` on `(0, 1]` (no interpolation across gaps is used).

Reference: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions
vs. anonymous pricing", *Games and Economic Behavior* 118 (2019), 494–510, §4.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- Positive finite top and scale for a triangular law with atom size `0 < q < 1`.
The degenerate case `q = 1` is a point mass, not a value of this parameter type. -/
structure TriParam where
  /-- Highest value of the buyer. -/
  v : ℝ
  /-- Scale of the continuous part; the top atom has probability `r / (v + r)`. -/
  r : ℝ
  v_pos : 0 < v
  r_pos : 0 < r

/-- The continuous part `p ↦ p / (p + r)` (clamped at `0` below). -/
noncomputable def triG (r x : ℝ) : ℝ := max x 0 / (max x 0 + r)

/-- The CDF of `TRI(v, r)`. -/
noncomputable def triCDFFun (v r x : ℝ) : ℝ := if v ≤ x then 1 else triG r x

lemma triG_den_pos {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 < max x 0 + r :=
  add_pos_of_nonneg_of_pos (le_max_right _ _) hr

lemma continuous_triG {r : ℝ} (hr : 0 < r) : Continuous (triG r) :=
  (continuous_id.max continuous_const).div ((continuous_id.max continuous_const).add
    continuous_const) fun x => (triG_den_pos hr x).ne'

lemma triG_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ triG r x :=
  div_nonneg (le_max_right _ _) (triG_den_pos hr x).le

lemma triG_le_one {r : ℝ} (hr : 0 < r) (x : ℝ) : triG r x ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right hr.le) (triG_den_pos hr x).le

lemma monotone_triG {r : ℝ} (hr : 0 < r) : Monotone (triG r) := by
  intro x y hxy
  unfold triG
  rw [div_le_div_iff₀ (triG_den_pos hr x) (triG_den_pos hr y)]
  have := max_le_max hxy (le_refl (0 : ℝ))
  nlinarith

lemma triG_of_pos {r x : ℝ} (hx : 0 < x) : triG r x = 1 / (1 + r / x) := by
  rw [triG, max_eq_left hx.le]
  field_simp

lemma monotone_triCDFFun (θ : TriParam) : Monotone (triCDFFun θ.v θ.r) := by
  intro x y hxy
  unfold triCDFFun
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans hxy) h2
  · exact triG_le_one θ.r_pos x
  · exact monotone_triG θ.r_pos hxy

lemma triCDFFun_rightCont (θ : TriParam) (x : ℝ) :
    ContinuousWithinAt (triCDFFun θ.v θ.r) (Set.Ici x) x := by
  by_cases hx : θ.v ≤ x
  · have heq : triCDFFun θ.v θ.r =ᶠ[𝓝[≥] x] fun _ => 1 :=
      eventually_nhdsWithin_of_forall fun y (hy : x ≤ y) => by
        simp [triCDFFun, hx.trans hy]
    exact (continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [triCDFFun, hx]))
  · push Not at hx
    have heq : triG θ.r =ᶠ[𝓝 x] triCDFFun θ.v θ.r := by
      filter_upwards [Iio_mem_nhds hx] with y (hy : y < θ.v)
      simp [triCDFFun, not_le.2 hy]
    exact ((continuous_triG θ.r_pos).continuousAt.congr heq).continuousWithinAt

/-- `TRI(v, r)` as a Stieltjes function. -/
noncomputable def triCDF (θ : TriParam) : StieltjesFunction ℝ where
  toFun := triCDFFun θ.v θ.r
  mono' := monotone_triCDFFun θ
  right_continuous' := triCDFFun_rightCont θ

lemma triCDF_tendsto_atBot (θ : TriParam) : Tendsto (triCDF θ) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    change 0 = triCDFFun θ.v θ.r x
    rw [triCDFFun, ite_eq_right (not_le.2 (hx.trans_lt θ.v_pos)), triG, max_eq_right hx, zero_div])

lemma triCDF_tendsto_atTop (θ : TriParam) : Tendsto (triCDF θ) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop θ.v] with x hx
    change 1 = triCDFFun θ.v θ.r x
    rw [triCDFFun, ite_eq_left hx])

/-- The triangular law `TRI(v, r)`. -/
noncomputable def triLaw (θ : TriParam) : Measure ℝ := (triCDF θ).measure

instance (θ : TriParam) : IsProbabilityMeasure (triLaw θ) :=
  (triCDF θ).isProbabilityMeasure (triCDF_tendsto_atBot θ) (triCDF_tendsto_atTop θ)

lemma triLaw_Iic (θ : TriParam) (x : ℝ) :
    triLaw θ (Set.Iic x) = ENNReal.ofReal (triCDFFun θ.v θ.r x) := by
  rw [triLaw, (triCDF θ).measure_Iic (triCDF_tendsto_atBot θ), sub_zero]; rfl

lemma triLaw_Iio (θ : TriParam) (x : ℝ) :
    triLaw θ (Set.Iio x) = ENNReal.ofReal (if θ.v < x then 1 else triG θ.r x) := by
  rw [triLaw, (triCDF θ).measure_Iio (triCDF_tendsto_atBot θ), sub_zero]
  congr 1
  apply leftLim_eq_of_tendsto
  split_ifs with hx
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with y hy
    change 1 = triCDFFun θ.v θ.r y
    rw [triCDFFun, ite_eq_left hy.1.le]
  · push Not at hx
    refine (((continuous_triG θ.r_pos).tendsto x).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    change triG θ.r y = triCDFFun θ.v θ.r y
    rw [triCDFFun, ite_eq_right (not_le.2 (hy.trans_le hx))]

lemma triLaw_Iio_zero (θ : TriParam) : triLaw θ (Set.Iio 0) = 0 := by
  rw [triLaw_Iio, ite_eq_right (not_lt.2 θ.v_pos.le), triG, max_self, zero_div, ENNReal.ofReal_zero]

lemma triLaw_Iic_toReal (θ : TriParam) {x : ℝ} (hx : 0 < x) :
    (triLaw θ (Set.Iic x)).toReal = 1 / (1 + if x < θ.v then θ.r / x else 0) := by
  rw [triLaw_Iic, triCDFFun]
  by_cases h : θ.v ≤ x
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h)]; norm_num
  · rw [ite_eq_right h, ite_eq_left (not_le.1 h), ENNReal.toReal_ofReal (triG_nonneg θ.r_pos _),
      triG_of_pos hx]

lemma triLaw_Iio_toReal (θ : TriParam) {x : ℝ} (hx : 0 < x) :
    (triLaw θ (Set.Iio x)).toReal = 1 / (1 + if x ≤ θ.v then θ.r / x else 0) := by
  rw [triLaw_Iio]
  by_cases h : θ.v < x
  · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]; norm_num
  · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), ENNReal.toReal_ofReal (triG_nonneg θ.r_pos _),
      triG_of_pos hx]


/-- The sale probability of a triangular law at a price `p`. -/
theorem acceptProb_triLaw (θ : TriParam) (p : ℝ) :
    acceptProb (triLaw θ) p = if θ.v < p then 0 else θ.r / (max p 0 + θ.r) := by
  have hden := triG_den_pos θ.r_pos p
  rw [acceptProb, ← compl_Iio, measureReal_compl measurableSet_Iio, measureReal_def,
    measureReal_def, triLaw_Iio, measure_univ, ENNReal.toReal_one]
  split_ifs
  · simp
  · rw [ENNReal.toReal_ofReal (triG_nonneg θ.r_pos p), triG]
    field_simp
    ring

/-- The upper end of the quantile level set of a triangular law. -/
theorem setOf_le_acceptProb_triLaw (θ : TriParam) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    {x | q ≤ acceptProb (triLaw θ) x} =
      Iic (if q ≤ θ.r / (θ.v + θ.r) then θ.v else θ.r * (1 - q) / q) := by
  have hv := θ.v_pos
  have hr := θ.r_pos
  ext x
  simp only [mem_ofPred_eq, mem_Iic, acceptProb_triLaw]
  have hden : 0 < max x 0 + θ.r := triG_den_pos hr x
  split_ifs with hx hq hq
  · refine ⟨fun h => absurd h (not_le.2 hq0), fun h => absurd (h.trans_lt hx) (lt_irrefl _)⟩
  · constructor
    · intro h; exact absurd h (not_le.2 hq0)
    · intro h
      exfalso
      have hc : θ.r * (1 - q) / q < θ.v := by
        rw [div_lt_iff₀ hq0]
        rw [le_div_iff₀ (by linarith)] at hq
        nlinarith
      linarith
  · refine ⟨fun _ => not_lt.1 hx, fun _ => ?_⟩
    rw [le_div_iff₀ hden]
    rw [le_div_iff₀ (by linarith)] at hq
    have hm : max x 0 ≤ θ.v := max_le (not_lt.1 hx) hv.le
    nlinarith
  · push Not at hq
    rw [le_div_iff₀ hden]
    have hc0 : 0 ≤ θ.r * (1 - q) / q := div_nonneg (mul_nonneg hr.le (by linarith)) hq0.le
    constructor
    · intro h
      have : max x 0 ≤ θ.r * (1 - q) / q := by
        rw [le_div_iff₀ hq0]; nlinarith
      exact (le_max_left x 0).trans this
    · intro h
      have : max x 0 ≤ θ.r * (1 - q) / q := max_le h hc0
      rw [le_div_iff₀ hq0] at this
      nlinarith

/-- On `(0, 1]` the raw revenue curve of `TRI(v, r)` is `q ↦ min (v q) (r (1 - q))`. -/
theorem revenueCurve_triLaw (θ : TriParam) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    revenueCurve (triLaw θ) q = min (θ.v * q) (θ.r * (1 - q)) := by
  have hv := θ.v_pos
  have hr := θ.r_pos
  rw [revenueCurve, quantilePrice, setOf_le_acceptProb_triLaw θ hq0 hq1, csSup_Iic]
  split_ifs with hq
  · rw [le_div_iff₀ (by linarith)] at hq
    rw [min_eq_left (by nlinarith)]; ring
  · push Not at hq
    rw [div_lt_iff₀ (by linarith)] at hq
    rw [min_eq_right (by nlinarith)]
    field_simp

/-- **Triangular laws are regular**: their raw revenue curve is concave on `(0, 1]`. -/
theorem isRegular_triLaw (θ : TriParam) : IsRegular (triLaw θ) := by
  have h1 : ConcaveOn ℝ (Ioc (0 : ℝ) 1) fun s : ℝ => θ.v * s := by
    simpa [smul_eq_mul] using (concaveOn_id (convex_Ioc (0 : ℝ) 1)).smul θ.v_pos.le
  have h2 : ConcaveOn ℝ (Ioc (0 : ℝ) 1) fun s : ℝ => θ.r * (1 - s) := by
    have h := (concaveOn_const θ.r (convex_Ioc (0 : ℝ) 1)).sub
      ((convexOn_id (convex_Ioc (0 : ℝ) 1)).smul θ.r_pos.le)
    have he : (fun s : ℝ => θ.r * (1 - s)) = (fun _ : ℝ => θ.r) - fun s : ℝ => θ.r • id s := by
      funext s; simp [smul_eq_mul]; ring
    rw [he]; exact h
  refine (h1.inf h2).congr fun q hq => ?_
  exact (revenueCurve_triLaw θ hq.1 hq.2).symm

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
