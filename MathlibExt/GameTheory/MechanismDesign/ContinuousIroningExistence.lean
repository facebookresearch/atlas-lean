/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuation
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! # Existence of ironed virtual values for continuous densities

For a normalized density `f` that is continuous and positive on `[0, h]`, ironing exists. In
tail-quantile coordinates `q = 1 - F v`, posting a price `v ∈ [0, h]` earns `v (1 - F v)`. The
least concave majorant of this revenue curve is the infimum of the lines above it. For
`0 < v < h` the ironed value at `v` is the left derivative of the majorant at `1 - F v`; at
`v = 0` and `v = h` it is the infimum and the supremum of the slopes at interior quantiles. Its
tail integral is the majorant itself, so it dominates the revenue curve, with equality at both
ends, and where the majorant lies strictly above the curve it is affine near the point, so the
ironed value is locally constant.

## Main results

* `revenueEnvelope`: the infimum of the lines above the revenue curve, which is its least
  concave majorant (`revenueEnvelope_le_of_concaveOn`).
* `envelopeIronedValue`: the ironed value built from its left derivative.
* `isIronedVirtualValue_envelopeIronedValue`: it satisfies `IsIronedVirtualValue`.
* `exists_isIronedVirtualValue`: every continuous positive density has an ironed virtual value.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §6,
  (6.1)–(6.5). Myerson irons the cumulative virtual value in the lower quantile with a convex
  minorant; in the tail quantile this is the least concave majorant of the revenue curve.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

open Set MeasureTheory Filter Topology

/-- `1 - ∫₀ᵛ f`. For a density `f` normalized on `[0, h]` and `v ∈ [0, h]` this is the tail mass
`1 - F v`, where `F` is the distribution function. -/
noncomputable def tailMass (f : ℝ → ℝ) (v : ℝ) : ℝ := 1 - ∫ t in (0 : ℝ)..v, f t

/-- `v (1 - ∫₀ᵛ f)`. For a density `f` normalized on `[0, h]` and a price `v ∈ [0, h]` this is the
revenue `v (1 - F v)` from posting the price `v`; compare `integral_postedPricePayment_mul_density`.
-/
noncomputable def postedRevenue (f : ℝ → ℝ) (v : ℝ) : ℝ := v * tailMass f v

/-- The lines `q ↦ a + b q` lying weakly above the revenue curve `1 - F v ↦ v (1 - F v)` for
`v ∈ [0, h]`. -/
def revenueMajorants (f : ℝ → ℝ) (h : ℝ) : Set (ℝ × ℝ) :=
  {ab | ∀ t ∈ Icc 0 h, postedRevenue f t ≤ ab.1 + ab.2 * tailMass f t}

/-- The least concave majorant of the revenue curve in tail-quantile coordinates: the infimum
of the lines above it. -/
noncomputable def revenueEnvelope (f : ℝ → ℝ) (h q : ℝ) : ℝ :=
  sInf ((fun ab : ℝ × ℝ ↦ ab.1 + ab.2 * q) '' revenueMajorants f h)

/-- The left derivative of the revenue envelope. -/
noncomputable def envelopeSlope (f : ℝ → ℝ) (h q : ℝ) : ℝ :=
  derivWithin (revenueEnvelope f h) (Iio q) q

/-- The ironed value built from the revenue envelope: at an interior value `v` it is the left
derivative of the envelope at the tail mass `1 - F v`; at the ends of the support it is the
infimum and supremum of the interior slopes. -/
noncomputable def envelopeIronedValue (f : ℝ → ℝ) (h v : ℝ) : ℝ :=
  if v ≤ 0 then ⨅ q : Ioo (0 : ℝ) 1, envelopeSlope f h q
  else if h ≤ v then ⨆ q : Ioo (0 : ℝ) 1, envelopeSlope f h q
  else envelopeSlope f h (tailMass f v)

section Density

/-! Throughout, `f` is continuous on `[0, h]` with `0 < h`; results that use positivity of `f` on
`[0, h]` or the normalization `∫₀ʰ f = 1` take them as hypotheses. -/

variable {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
  (hpos : ∀ t ∈ Icc 0 h, 0 < f t)

include hfc in
private theorem intervalIntegrable_of_subset {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ h) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (hfc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

include hh hfc in
/-- For a density continuous on `[0, h]`, the tail mass is continuous on `[0, h]`. -/
theorem continuousOn_tailMass : ContinuousOn (tailMass f) (Icc 0 h) := by
  have hi : IntegrableOn f (uIcc 0 h) := by
    rw [uIcc_of_le hh.le]
    exact hfc.integrableOn_Icc
  exact continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval hi |>.mono
    (by rw [uIcc_of_le hh.le]))

/-- All of the mass lies above `0`. -/
theorem tailMass_zero : tailMass f 0 = 1 := by
  simp [tailMass]

/-- No mass lies above the top of the support. -/
theorem tailMass_of_total (hf : ∫ t in (0 : ℝ)..h, f t = 1) : tailMass f h = 0 := by
  simp [tailMass, hf]

include hfc in
/-- Over `[s, t] ⊆ [0, h]` the tail mass drops by the mass of `[s, t]`. -/
theorem tailMass_sub_tailMass {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ h) :
    tailMass f s - tailMass f t = ∫ x in s..t, f x := by
  unfold tailMass
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_subset hfc le_rfl (hst.trans ht) hs)
    (intervalIntegrable_of_subset hfc hs ht hst)]
  ring

include hfc hpos in
/-- For a density continuous and positive on `[0, h]`, the tail mass is strictly decreasing on
`[0, h]`. -/
theorem tailMass_lt_tailMass {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ h) :
    tailMass f t < tailMass f s := by
  have := tailMass_sub_tailMass hfc hs hst.le ht
  have hp : 0 < ∫ x in s..t, f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_of_subset hfc hs ht hst.le)
      (fun x hx ↦ hpos x ⟨hs.trans hx.1.le, hx.2.le.trans ht⟩) hst
  linarith

include hfc hpos in
/-- For a normalized density continuous and positive on `[0, h]`, the tail mass lies in `[0, 1]`
at every `t ∈ [0, h]`. -/
theorem tailMass_mem_Icc (hf : ∫ t in (0 : ℝ)..h, f t = 1) {t : ℝ} (ht : t ∈ Icc 0 h) :
    tailMass f t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rcases eq_or_lt_of_le ht.2 with he | hlt
    · rw [he, tailMass_of_total hf]
    · rw [← tailMass_of_total (f := f) hf]
      exact (tailMass_lt_tailMass hfc hpos ht.1 hlt le_rfl).le
  · rcases eq_or_lt_of_le ht.1 with he | hlt
    · rw [← he, tailMass_zero]
    · rw [← tailMass_zero (f := f)]
      exact (tailMass_lt_tailMass hfc hpos le_rfl hlt ht.2).le

include hfc in
/-- For a density continuous on `[0, h]`, the tail mass has derivative `-f t` at every
`t ∈ (0, h)`. -/
theorem hasDerivAt_tailMass {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (tailMass f) (-f t) t := by
  have hc : ContinuousAt f t := hfc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hm : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    (hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_subset hfc le_rfl ht.2.le ht.1.le) hm hc
  exact this.const_sub 1

include hh hfc hpos in
/-- A density continuous and positive on `[0, h]` is bounded below there by a positive constant. -/
private theorem exists_pos_le_density : ∃ m > 0, ∀ t ∈ Icc 0 h, m ≤ f t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hh.le) hfc
  exact ⟨f t₀, hpos t₀ ht₀, fun t ht ↦ hmin ht⟩

include hh hfc in
/-- For a normalized density continuous on `[0, h]`, every value in `[0, 1]` is the tail mass at
some `t ∈ [0, h]`. -/
theorem exists_tailMass_eq (hf : ∫ t in (0 : ℝ)..h, f t = 1) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc 0 h, tailMass f t = q := by
  have := intermediate_value_Icc' hh.le (continuousOn_tailMass hh hfc)
  rw [tailMass_zero, tailMass_of_total hf] at this
  exact this hq

include hfc hpos in
/-- For a normalized density continuous and positive on `[0, h]`, posting a price in `[0, h]` earns
a nonnegative revenue. -/
theorem postedRevenue_nonneg (hf : ∫ t in (0 : ℝ)..h, f t = 1) {t : ℝ} (ht : t ∈ Icc 0 h) :
    0 ≤ postedRevenue f t :=
  mul_nonneg ht.1 (tailMass_mem_Icc hfc hpos hf ht).1

end Density

section Envelope

/-! Throughout, `f` is continuous and positive on `[0, h]`, `0 < h`, and `∫₀ʰ f = 1`. -/

variable {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
  (hpos : ∀ t ∈ Icc 0 h, 0 < f t) (hf : ∫ t in (0 : ℝ)..h, f t = 1)

include hfc hpos hf in
/-- The line `q ↦ h q` lies above the revenue curve. -/
private theorem linear_mem_revenueMajorants : ((0 : ℝ), h) ∈ revenueMajorants f h := by
  intro t ht
  change t * tailMass f t ≤ 0 + h * tailMass f t
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right ht.2 (tailMass_mem_Icc hfc hpos hf ht).1

include hfc hpos hf in
/-- If `0 < m` and `m ≤ f t` for every `t ∈ [0, h]`, the line `q ↦ (1 - q) / m` lies above the
revenue curve. -/
private theorem inv_mem_revenueMajorants {m : ℝ} (hm : 0 < m) (hmf : ∀ t ∈ Icc 0 h, m ≤ f t) :
    (m⁻¹, -m⁻¹) ∈ revenueMajorants f h := by
  intro t ht
  have hS := tailMass_mem_Icc hfc hpos hf ht
  have hF : m * t ≤ 1 - tailMass f t := by
    have hle : (∫ _ in (0 : ℝ)..t, m) ≤ ∫ x in (0 : ℝ)..t, f x :=
      intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
        (intervalIntegrable_of_subset hfc le_rfl ht.2 ht.1)
        (fun x hx ↦ hmf x ⟨hx.1, hx.2.trans ht.2⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    unfold tailMass
    linarith
  have h1 : t * tailMass f t ≤ t := mul_le_of_le_one_right ht.1 hS.2
  have h2 : t ≤ m⁻¹ * (1 - tailMass f t) := by
    rw [le_inv_mul_iff₀ hm]
    linarith
  change t * tailMass f t ≤ m⁻¹ + -m⁻¹ * tailMass f t
  linarith [show m⁻¹ * (1 - tailMass f t) = m⁻¹ + -m⁻¹ * tailMass f t by ring]

include hh hfc hpos hf in
/-- Every line above the revenue curve is nonnegative on `[0, 1]`. -/
theorem revenueMajorants_nonneg {ab : ℝ × ℝ} (hab : ab ∈ revenueMajorants f h) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ ab.1 + ab.2 * q := by
  obtain ⟨t, ht, rfl⟩ := exists_tailMass_eq hh hfc hf hq
  exact (postedRevenue_nonneg hfc hpos hf ht).trans (hab t ht)

include hh hfc hpos hf in
/-- On `[0, 1]`, the lines above the revenue curve are bounded below by `0`. -/
private theorem bddBelow_revenueMajorants {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    BddBelow ((fun ab : ℝ × ℝ ↦ ab.1 + ab.2 * q) '' revenueMajorants f h) :=
  ⟨0, by
    rintro _ ⟨ab, hab, rfl⟩
    exact revenueMajorants_nonneg hh hfc hpos hf hab hq⟩

include hfc hpos hf in
/-- Some line lies above the revenue curve. -/
private theorem nonempty_revenueMajorants (q : ℝ) :
    ((fun ab : ℝ × ℝ ↦ ab.1 + ab.2 * q) '' revenueMajorants f h).Nonempty :=
  ⟨_, ⟨_, linear_mem_revenueMajorants hfc hpos hf, rfl⟩⟩

include hh hfc hpos hf in
/-- At every `q ∈ [0, 1]`, the envelope lies below every line above the revenue curve. -/
theorem revenueEnvelope_le {ab : ℝ × ℝ} (hab : ab ∈ revenueMajorants f h) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : revenueEnvelope f h q ≤ ab.1 + ab.2 * q :=
  csInf_le (bddBelow_revenueMajorants hh hfc hpos hf hq) ⟨ab, hab, rfl⟩

include hfc hpos hf in
/-- **Majorization.** The envelope lies above the revenue curve. -/
theorem postedRevenue_le_revenueEnvelope {t : ℝ} (ht : t ∈ Icc 0 h) :
    postedRevenue f t ≤ revenueEnvelope f h (tailMass f t) :=
  le_csInf (nonempty_revenueMajorants hfc hpos hf _) (by
    rintro _ ⟨ab, hab, rfl⟩
    exact hab t ht)

include hh hfc hpos hf in
/-- The envelope is nonnegative on `[0, 1]`. -/
theorem revenueEnvelope_nonneg {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ revenueEnvelope f h q :=
  le_csInf (nonempty_revenueMajorants hfc hpos hf _) (by
    rintro _ ⟨ab, hab, rfl⟩
    exact revenueMajorants_nonneg hh hfc hpos hf hab hq)

include hh hfc hpos hf in
/-- **Concavity.** As an infimum of lines, the envelope is concave on `[0, 1]`. -/
theorem concaveOn_revenueEnvelope : ConcaveOn ℝ (Icc 0 1) (revenueEnvelope f h) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_csInf (nonempty_revenueMajorants hfc hpos hf _) ?_
  rintro _ ⟨ab, hab', rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (revenueEnvelope_le hh hfc hpos hf hab' hx) ha
  have h2 := mul_le_mul_of_nonneg_left (revenueEnvelope_le hh hfc hpos hf hab' hy) hb
  have e : a * ab.1 + b * ab.1 = ab.1 := by rw [← add_mul, hab, one_mul]
  linarith

include hh hfc hpos hf in
/-- On `[0, 1]`, the envelope is at most `h q`. -/
theorem revenueEnvelope_le_mul {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    revenueEnvelope f h q ≤ h * q := by
  simpa using revenueEnvelope_le hh hfc hpos hf (linear_mem_revenueMajorants hfc hpos hf) hq

include hh hfc hpos hf in
/-- If `0 < m` and `m ≤ f t` for every `t ∈ [0, h]`, the envelope is at most `(1 - q) / m` on
`[0, 1]`. -/
theorem revenueEnvelope_le_inv {m : ℝ} (hm : 0 < m) (hmf : ∀ t ∈ Icc 0 h, m ≤ f t) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : revenueEnvelope f h q ≤ m⁻¹ * (1 - q) := by
  have := revenueEnvelope_le hh hfc hpos hf (inv_mem_revenueMajorants hfc hpos hf hm hmf) hq
  linarith [show m⁻¹ * (1 - q) = m⁻¹ + -m⁻¹ * q by ring]

include hh hfc hpos hf in
/-- **Endpoint.** The envelope vanishes at the zero quantile, the top of the support. -/
theorem revenueEnvelope_zero : revenueEnvelope f h 0 = 0 :=
  le_antisymm (by simpa using revenueEnvelope_le_mul hh hfc hpos hf (q := 0) (by simp))
    (revenueEnvelope_nonneg hh hfc hpos hf (by simp))

include hh hfc hpos hf in
/-- **Endpoint.** The envelope vanishes at the unit quantile, the bottom of the support, where
posting the price `0` earns nothing. -/
theorem revenueEnvelope_one : revenueEnvelope f h 1 = 0 := by
  obtain ⟨m, hm, hmf⟩ := exists_pos_le_density hh hfc hpos
  exact le_antisymm (by simpa using revenueEnvelope_le_inv hh hfc hpos hf hm hmf (q := 1) (by simp))
    (revenueEnvelope_nonneg hh hfc hpos hf (by simp))

include hh hfc hpos hf in
/-- The envelope is continuous on `[0, 1]`, including the endpoints. -/
theorem continuousOn_revenueEnvelope : ContinuousOn (revenueEnvelope f h) (Icc 0 1) := by
  obtain ⟨m, hm, hmf⟩ := exists_pos_le_density hh hfc hpos
  intro q hq
  rcases eq_or_lt_of_le hq.1 with rfl | h0
  · rw [ContinuousWithinAt, revenueEnvelope_zero hh hfc hpos hf]
    have hc : Continuous fun x : ℝ ↦ h * x := by fun_prop
    have ht : Tendsto (fun x : ℝ ↦ h * x) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (eventually_nhdsWithin_of_forall fun x hx ↦ revenueEnvelope_nonneg hh hfc hpos hf hx)
      (eventually_nhdsWithin_of_forall fun x hx ↦ revenueEnvelope_le_mul hh hfc hpos hf hx)
  rcases eq_or_lt_of_le hq.2 with rfl | h1
  · rw [ContinuousWithinAt, revenueEnvelope_one hh hfc hpos hf]
    have hc : Continuous fun x : ℝ ↦ m⁻¹ * (1 - x) := by fun_prop
    have ht : Tendsto (fun x : ℝ ↦ m⁻¹ * (1 - x)) (𝓝[Icc 0 1] 1) (𝓝 0) := by
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (eventually_nhdsWithin_of_forall fun x hx ↦ revenueEnvelope_nonneg hh hfc hpos hf hx)
      (eventually_nhdsWithin_of_forall fun x hx ↦ revenueEnvelope_le_inv hh hfc hpos hf hm hmf hx)
  have hi : q ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ⟨h0, h1⟩
  exact ((concaveOn_revenueEnvelope hh hfc hpos hf).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds hi)).continuousWithinAt

end Envelope

section Slope

/-! Throughout, `f` is continuous and positive on `[0, h]`, `0 < h`, and `∫₀ʰ f = 1`. Slopes are
taken at interior quantiles `q ∈ (0, 1)` and compared with points of `[0, 1]`. -/

variable {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
  (hpos : ∀ t ∈ Icc 0 h, 0 < f t) (hf : ∫ t in (0 : ℝ)..h, f t = 1)

private theorem mem_interior_Icc {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    q ∈ interior (Icc (0 : ℝ) 1) := by
  rw [interior_Icc]
  exact hq

private theorem derivWithin_neg_envelope (s : Set ℝ) (q : ℝ) :
    derivWithin (-revenueEnvelope f h) s q = -derivWithin (revenueEnvelope f h) s q :=
  derivWithin.neg

include hh hfc hpos hf in
/-- At every interior quantile `q ∈ (0, 1)`, the envelope has a left derivative. -/
theorem differentiableWithinAt_Iio_revenueEnvelope {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    DifferentiableWithinAt ℝ (revenueEnvelope f h) (Iio q) q := by
  simpa using ((concaveOn_revenueEnvelope hh hfc hpos hf).neg
    |>.differentiableWithinAt_Iio_of_mem_interior (mem_interior_Icc hq)).neg

include hh hfc hpos hf in
/-- At every interior quantile `q ∈ (0, 1)`, the envelope has a right derivative. -/
theorem differentiableWithinAt_Ioi_revenueEnvelope {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    DifferentiableWithinAt ℝ (revenueEnvelope f h) (Ioi q) q := by
  simpa using ((concaveOn_revenueEnvelope hh hfc hpos hf).neg
    |>.differentiableWithinAt_Ioi_of_mem_interior (mem_interior_Icc hq)).neg

include hh hfc hpos hf in
/-- At an interior quantile `q ∈ (0, 1)`, the envelope slope is the left derivative of the
envelope. -/
theorem hasDerivWithinAt_envelopeSlope {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (revenueEnvelope f h) (envelopeSlope f h q) (Iio q) q :=
  (differentiableWithinAt_Iio_revenueEnvelope hh hfc hpos hf hq).hasDerivWithinAt

include hh hfc hpos hf in
/-- At an interior quantile `q ∈ (0, 1)`, the right derivative of the concave envelope is at most
its left derivative. -/
theorem rightDeriv_le_envelopeSlope {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    derivWithin (revenueEnvelope f h) (Ioi q) q ≤ envelopeSlope f h q := by
  have := (concaveOn_revenueEnvelope hh hfc hpos hf).neg.leftDeriv_le_rightDeriv_of_mem_interior
    (mem_interior_Icc hq)
  rw [derivWithin_neg_envelope, derivWithin_neg_envelope] at this
  unfold envelopeSlope
  linarith

include hh hfc hpos hf in
/-- At an interior quantile `q ∈ (0, 1)`, the left derivative is at most the slope of the chord
from every `p ∈ [0, 1]` with `p < q`. -/
theorem envelopeSlope_le_slope {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hpq : p < q) : envelopeSlope f h q ≤ slope (revenueEnvelope f h) p q :=
  (concaveOn_revenueEnvelope hh hfc hpos hf).leftDeriv_le_slope hp (Ioo_subset_Icc_self hq) hpq
    (differentiableWithinAt_Iio_revenueEnvelope hh hfc hpos hf hq)

include hh hfc hpos hf in
/-- At an interior quantile `q ∈ (0, 1)`, the left derivative is at least the slope of the chord
to every `r ∈ [0, 1]` with `q < r`. -/
theorem slope_le_envelopeSlope {q r : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hqr : q < r) : slope (revenueEnvelope f h) q r ≤ envelopeSlope f h q :=
  ((concaveOn_revenueEnvelope hh hfc hpos hf).slope_le_rightDeriv (Ioo_subset_Icc_self hq) hr hqr
    (differentiableWithinAt_Ioi_revenueEnvelope hh hfc hpos hf hq)).trans
    (rightDeriv_le_envelopeSlope hh hfc hpos hf hq)

include hh hfc hpos hf in
/-- The envelope slope is nonincreasing on the interior quantiles `(0, 1)`. -/
theorem antitoneOn_envelopeSlope : AntitoneOn (envelopeSlope f h) (Ioo 0 1) := by
  intro x hx y hy hxy
  have := (concaveOn_revenueEnvelope hh hfc hpos hf).neg.monotoneOn_leftDeriv
    (mem_interior_Icc hx) (mem_interior_Icc hy) hxy
  simp only [derivWithin_neg_envelope] at this
  unfold envelopeSlope
  linarith

include hh hfc hpos hf in
/-- **Supporting line.** At an interior quantile `q₀ ∈ (0, 1)`, the tangent line from the left
lies above the envelope on all of `[0, 1]`. -/
theorem revenueEnvelope_le_line {q₀ q : ℝ} (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    revenueEnvelope f h q ≤
      revenueEnvelope f h q₀ + envelopeSlope f h q₀ * (q - q₀) := by
  rcases lt_trichotomy q q₀ with hlt | rfl | hgt
  · have := envelopeSlope_le_slope hh hfc hpos hf hq hq₀ hlt
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at this
    linarith
  · simp
  · have := slope_le_envelopeSlope hh hfc hpos hf hq₀ hq hgt
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at this
    linarith

include hh hfc hpos hf in
/-- At every interior quantile, the envelope slope is at most `h`. -/
theorem envelopeSlope_le {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : envelopeSlope f h q ≤ h := by
  have := envelopeSlope_le_slope hh hfc hpos hf (p := 0) ⟨le_rfl, zero_le_one⟩ hq hq.1
  rw [slope_def_field, revenueEnvelope_zero hh hfc hpos hf, sub_zero, sub_zero] at this
  have hb := revenueEnvelope_le_mul hh hfc hpos hf (Ioo_subset_Icc_self hq)
  exact this.trans (by rw [div_le_iff₀ hq.1]; linarith)

include hh hfc hpos hf in
/-- If `0 < m` and `m ≤ f t` for every `t ∈ [0, h]`, the envelope slope at every interior
quantile is at least `-1 / m`. -/
theorem le_envelopeSlope {m : ℝ} (hm : 0 < m) (hmf : ∀ t ∈ Icc 0 h, m ≤ f t) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) : -m⁻¹ ≤ envelopeSlope f h q := by
  have := slope_le_envelopeSlope hh hfc hpos hf hq ⟨zero_le_one, le_rfl⟩ hq.2
  rw [slope_def_field, revenueEnvelope_one hh hfc hpos hf] at this
  have hb := revenueEnvelope_le_inv hh hfc hpos hf hm hmf (Ioo_subset_Icc_self hq)
  refine le_trans ?_ this
  rw [le_div_iff₀ (sub_pos.2 hq.2)]
  linarith

/-- A concave function on `[0, 1]` lies below its left tangent line at an interior point. -/
private theorem concaveOn_le_leftTangent {D : ℝ → ℝ} (hD : ConcaveOn ℝ (Icc 0 1) D) {q₀ q : ℝ}
    (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    D q ≤ D q₀ + derivWithin D (Iio q₀) q₀ * (q - q₀) := by
  have hi := mem_interior_Icc hq₀
  have hN := hD.neg
  have hdL : DifferentiableWithinAt ℝ (-D) (Iio q₀) q₀ :=
    hN.differentiableWithinAt_Iio_of_mem_interior hi
  have hdR : DifferentiableWithinAt ℝ (-D) (Ioi q₀) q₀ :=
    hN.differentiableWithinAt_Ioi_of_mem_interior hi
  have hneg : ∀ s : Set ℝ, derivWithin (-D) s q₀ = -derivWithin D s q₀ :=
    fun _ ↦ derivWithin.neg
  rcases lt_trichotomy q q₀ with hlt | rfl | hgt
  · have h := hN.slope_le_leftDeriv hq (Ioo_subset_Icc_self hq₀) hlt hdL
    rw [hneg, slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at h
    simp only [Pi.neg_apply] at h
    nlinarith
  · simp
  · have h1 := hN.rightDeriv_le_slope (Ioo_subset_Icc_self hq₀) hq hgt hdR
    have h2 := hN.leftDeriv_le_rightDeriv_of_mem_interior hi
    rw [hneg, hneg] at h2
    rw [hneg, slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at h1
    simp only [Pi.neg_apply] at h1
    nlinarith

include hh hfc hpos hf in
/-- **Leastness.** The revenue envelope lies below every concave function on `[0, 1]` that lies
above the revenue curve, so it is the least concave majorant. -/
theorem revenueEnvelope_le_of_concaveOn {D : ℝ → ℝ} (hD : ConcaveOn ℝ (Icc 0 1) D)
    (hRD : ∀ t ∈ Icc 0 h, postedRevenue f t ≤ D (tailMass f t)) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : revenueEnvelope f h q ≤ D q := by
  rcases eq_or_lt_of_le hq.1 with rfl | h0
  · rw [revenueEnvelope_zero hh hfc hpos hf]
    have := hRD h ⟨hh.le, le_rfl⟩
    rwa [tailMass_of_total hf, postedRevenue, tailMass_of_total hf, mul_zero] at this
  rcases eq_or_lt_of_le hq.2 with rfl | h1
  · rw [revenueEnvelope_one hh hfc hpos hf]
    have := hRD 0 ⟨le_rfl, hh.le⟩
    rwa [tailMass_zero, postedRevenue, zero_mul] at this
  set s := derivWithin D (Iio q) q
  have hmem : (D q - s * q, s) ∈ revenueMajorants f h := fun t ht ↦ by
    have hr := hRD t ht
    have h2 := concaveOn_le_leftTangent hD ⟨h0, h1⟩ (tailMass_mem_Icc hfc hpos hf ht)
    change postedRevenue f t ≤ D q - s * q + s * tailMass f t
    linarith
  have := revenueEnvelope_le hh hfc hpos hf hmem hq
  change revenueEnvelope f h q ≤ D q - s * q + s * q at this
  linarith

end Slope

section Ironed

/-! Throughout, `f` is continuous and positive on `[0, h]`, `0 < h`, and `∫₀ʰ f = 1`. -/

variable {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
  (hpos : ∀ t ∈ Icc 0 h, 0 < f t) (hf : ∫ t in (0 : ℝ)..h, f t = 1)

include hfc hpos hf in
/-- For a normalized density continuous and positive on `[0, h]`, the tail mass lies in `(0, 1)` at
every `t ∈ (0, h)`. -/
theorem tailMass_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 h) : tailMass f t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [← tailMass_of_total (f := f) hf]
    exact tailMass_lt_tailMass hfc hpos ht.1.le ht.2 le_rfl
  · rw [← tailMass_zero (f := f)]
    exact tailMass_lt_tailMass hfc hpos le_rfl ht.1 ht.2.le

include hfc hpos in
/-- For a density continuous and positive on `[0, h]`, the tail mass is nonincreasing on
`[0, h]`. -/
theorem tailMass_le_tailMass {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ h) :
    tailMass f t ≤ tailMass f s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact (tailMass_lt_tailMass hfc hpos hs hlt ht).le

/-- At every `t ∈ (0, h)`, the envelope ironed value is the envelope slope at the tail mass. -/
theorem envelopeIronedValue_of_mem {t : ℝ} (ht : t ∈ Ioo 0 h) :
    envelopeIronedValue f h t = envelopeSlope f h (tailMass f t) := by
  unfold envelopeIronedValue
  rw [ite_eq_right (not_le.2 ht.1), ite_eq_right (not_le.2 ht.2)]

include hh hfc hpos hf in
/-- For a normalized density continuous and positive on `[0, h]`, the envelope slopes at interior
quantiles are bounded below. -/
theorem bddBelow_envelopeSlope :
    BddBelow (range fun q : Ioo (0 : ℝ) 1 ↦ envelopeSlope f h q) := by
  obtain ⟨m, hm, hmf⟩ := exists_pos_le_density hh hfc hpos
  exact ⟨-m⁻¹, by
    rintro _ ⟨q, rfl⟩
    exact le_envelopeSlope hh hfc hpos hf hm hmf q.2⟩

include hh hfc hpos hf in
/-- For a normalized density continuous and positive on `[0, h]`, the envelope slopes at interior
quantiles are bounded above. -/
theorem bddAbove_envelopeSlope :
    BddAbove (range fun q : Ioo (0 : ℝ) 1 ↦ envelopeSlope f h q) :=
  ⟨h, by
    rintro _ ⟨q, rfl⟩
    exact envelopeSlope_le hh hfc hpos hf q.2⟩

include hh hfc hpos hf in
/-- **Monotonicity.** For a normalized density continuous and positive on `[0, h]`, the envelope
ironed value is nondecreasing on `[0, h]`. -/
theorem monotoneOn_envelopeIronedValue : MonotoneOn (envelopeIronedValue f h) (Icc 0 h) := by
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hB := bddBelow_envelopeSlope hh hfc hpos hf
  have hA := bddAbove_envelopeSlope hh hfc hpos hf
  intro s hs t ht hst
  unfold envelopeIronedValue
  by_cases hs0 : s ≤ 0
  · rw [ite_eq_left hs0]
    split_ifs with ht0 ht1
    · exact le_rfl
    · exact ciInf_le_ciSup hB hA
    · exact ciInf_le hB ⟨tailMass f t,
        tailMass_mem_Ioo hfc hpos hf ⟨lt_of_not_ge ht0, lt_of_not_ge ht1⟩⟩
  · have hs0' : 0 < s := lt_of_not_ge hs0
    rw [ite_eq_right hs0, ite_eq_right (by linarith : ¬ t ≤ 0)]
    by_cases hsh : h ≤ s
    · rw [ite_eq_left hsh, ite_eq_left (hsh.trans hst)]
    · have hsm : s ∈ Ioo 0 h := ⟨hs0', lt_of_not_ge hsh⟩
      rw [ite_eq_right hsh]
      split_ifs with hth
      · exact le_ciSup hA ⟨tailMass f s, tailMass_mem_Ioo hfc hpos hf hsm⟩
      · have htm : t ∈ Ioo 0 h := ⟨by linarith, lt_of_not_ge hth⟩
        exact antitoneOn_envelopeSlope hh hfc hpos hf (tailMass_mem_Ioo hfc hpos hf htm)
          (tailMass_mem_Ioo hfc hpos hf hsm) (tailMass_le_tailMass hfc hpos hs0'.le hst ht.2)

include hh hfc hpos in
/-- For a price `v ∈ [0, h]`, the tail integral of the virtual value from `v` is the revenue of
posting the price `v`. -/
theorem virtualTail_virtualValue_eq {v : ℝ} (hv : v ∈ Icc 0 h) :
    virtualTail f (virtualValue f 0 h hf) v h = postedRevenue f v := by
  unfold virtualTail
  have hS := (continuousOn_tailMass hh hfc).mono (Icc_subset_Icc hv.1 le_rfl)
  have he : EqOn (fun t ↦ virtualValue f 0 h hf t * f t) (fun t ↦ t * f t - tailMass f t)
      (uIcc v h) := by
    intro t ht
    rw [uIcc_of_le hv.2] at ht
    exact virtualValue_mul_density hf (hpos t ⟨hv.1.trans ht.1, ht.2⟩).ne'
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.2 (f := fun t ↦ -(t * tailMass f t))
      (f' := fun t ↦ t * f t - tailMass f t)
      (continuousOn_id.mul hS).neg
      (fun x hx ↦ by
        have hd := ((hasDerivAt_id' x).mul
          (hasDerivAt_tailMass hfc ⟨hv.1.trans_lt hx.1, hx.2⟩)).neg
        convert hd using 1
        ring)
      (ContinuousOn.intervalIntegrable_of_Icc hv.2 (by
        exact (continuousOn_id.mul (hfc.mono (Icc_subset_Icc hv.1 le_rfl))).sub hS)),
    tailMass_of_total hf]
  unfold postedRevenue
  ring

include hh hfc hpos hf in
/-- For `v ∈ [0, h]`, the tail integral of the envelope ironed value from `v` is the revenue
envelope at the tail mass `1 - F v`. -/
theorem virtualTail_envelopeIronedValue {v : ℝ} (hv : v ∈ Icc 0 h) :
    virtualTail f (envelopeIronedValue f h) v h = revenueEnvelope f h (tailMass f v) := by
  unfold virtualTail
  have hmaps : MapsTo (tailMass f) (Icc v h) (Icc 0 1) :=
    fun t ht ↦ tailMass_mem_Icc hfc hpos hf ⟨hv.1.trans ht.1, ht.2⟩
  have hcont : ContinuousOn (fun t ↦ -revenueEnvelope f h (tailMass f t)) (Icc v h) :=
    ((continuousOn_revenueEnvelope hh hfc hpos hf).comp
      ((continuousOn_tailMass hh hfc).mono (Icc_subset_Icc hv.1 le_rfl)) hmaps).neg
  have hderiv : ∀ x ∈ Ioo v h, HasDerivWithinAt (fun t ↦ -revenueEnvelope f h (tailMass f t))
      (envelopeIronedValue f h x * f x) (Ioi x) x := by
    intro x hx
    have hx0 : x ∈ Ioo 0 h := ⟨hv.1.trans_lt hx.1, hx.2⟩
    have hC := hasDerivWithinAt_envelopeSlope hh hfc hpos hf (tailMass_mem_Ioo hfc hpos hf hx0)
    have hSd : HasDerivWithinAt (tailMass f) (-f x) (Ioo x h) x :=
      (hasDerivAt_tailMass hfc hx0).hasDerivWithinAt
    have hm : MapsTo (tailMass f) (Ioo x h) (Iio (tailMass f x)) :=
      fun t ht ↦ tailMass_lt_tailMass hfc hpos hx0.1.le ht.1 ht.2.le
    have := ((hC.comp x hSd hm).neg).Ioi_of_Ioo hx.2
    rw [envelopeIronedValue_of_mem hx0]
    convert this using 1
    · rfl
    · ring
  have hint : IntervalIntegrable (fun t ↦ envelopeIronedValue f h t * f t) volume v h := by
    refine IntervalIntegrable.mul_continuousOn ?_ ?_
    · refine MonotoneOn.intervalIntegrable ?_
      rw [uIcc_of_le hv.2]
      exact (monotoneOn_envelopeIronedValue hh hfc hpos hf).mono (Icc_subset_Icc hv.1 le_rfl)
    · rw [uIcc_of_le hv.2]
      exact hfc.mono (Icc_subset_Icc hv.1 le_rfl)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv.2 hcont hderiv hint,
    tailMass_of_total hf, revenueEnvelope_zero hh hfc hpos hf]
  ring

end Ironed

section Pooling

/-! Throughout, `f` is continuous and positive on `[0, h]`, `0 < h`, and `∫₀ʰ f = 1`. -/

variable {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
  (hpos : ∀ t ∈ Icc 0 h, 0 < f t) (hf : ∫ t in (0 : ℝ)..h, f t = 1)

include hh hfc in
/-- For a density continuous on `[0, h]`, the posted-price revenue is continuous on `[0, h]`. -/
theorem continuousOn_postedRevenue : ContinuousOn (postedRevenue f) (Icc 0 h) :=
  continuousOn_id.mul (continuousOn_tailMass hh hfc)

include hh hfc hpos hf in
/-- Lowering a line above the revenue curve at `q₀` is impossible: if a tilted and lowered copy
of the tangent line at `q₀` stays above the curve, the lowering is not positive. -/
private theorem not_lt_of_tilt {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (κ δ : ℝ)
    (hall : ∀ t ∈ Icc 0 h, δ ≤ revenueEnvelope f h q₀ + envelopeSlope f h q₀ *
      (tailMass f t - q₀) - postedRevenue f t + κ * (tailMass f t - q₀)) : δ ≤ 0 := by
  set D := envelopeSlope f h q₀
  set c := revenueEnvelope f h q₀
  have hmem : (c - D * q₀ - κ * q₀ - δ, D + κ) ∈ revenueMajorants f h := fun t ht ↦ by
    have := hall t ht
    change postedRevenue f t ≤ c - D * q₀ - κ * q₀ - δ + (D + κ) * tailMass f t
    linarith
  have := revenueEnvelope_le hh hfc hpos hf hmem (Ioo_subset_Icc_self hq₀)
  change c ≤ c - D * q₀ - κ * q₀ - δ + (D + κ) * q₀ at this
  linarith

include hh hfc hpos hf in
/-- **Pooling.** Where the envelope lies strictly above the revenue curve, the envelope ironed
value is locally constant. -/
theorem envelopeIronedValue_locally_constant {v : ℝ} (hv : v ∈ Icc 0 h)
    (hgap : postedRevenue f v < revenueEnvelope f h (tailMass f v)) :
    ∃ ε > 0, ∀ t ∈ Icc 0 h, |t - v| < ε →
      envelopeIronedValue f h t = envelopeIronedValue f h v := by
  have hv0 : 0 < v := by
    rcases eq_or_lt_of_le hv.1 with he | hlt
    · rw [← he, tailMass_zero, revenueEnvelope_one hh hfc hpos hf] at hgap
      simp [postedRevenue] at hgap
    · exact hlt
  have hvh : v < h := by
    rcases eq_or_lt_of_le hv.2 with he | hlt
    · rw [he, tailMass_of_total hf, revenueEnvelope_zero hh hfc hpos hf] at hgap
      simp [postedRevenue, tailMass_of_total hf] at hgap
    · exact hlt
  have hvI : v ∈ Ioo 0 h := ⟨hv0, hvh⟩
  have hq₀ := tailMass_mem_Ioo hfc hpos hf hvI
  set q₀ := tailMass f v with hq₀def
  set D := envelopeSlope f h q₀ with hDdef
  set c := revenueEnvelope f h q₀ with hcdef
  have hSI : ∀ t ∈ Icc 0 h, tailMass f t ∈ Icc (0 : ℝ) 1 :=
    fun t ht ↦ tailMass_mem_Icc hfc hpos hf ht
  have hCL : ∀ q ∈ Icc (0 : ℝ) 1, revenueEnvelope f h q ≤ c + D * (q - q₀) :=
    fun q hq ↦ revenueEnvelope_le_line hh hfc hpos hf hq₀ hq
  -- The gap between the tangent line and the revenue curve.
  set E : ℝ → ℝ := fun t ↦ c + D * (tailMass f t - q₀) - postedRevenue f t with hEdef
  have hE0 : ∀ t ∈ Icc 0 h, 0 ≤ E t := fun t ht ↦ sub_nonneg.2
    ((postedRevenue_le_revenueEnvelope hfc hpos hf ht).trans (hCL _ (hSI t ht)))
  have hEv : 0 < E v := by
    simp only [hEdef, ← hq₀def, sub_self, mul_zero, add_zero]
    linarith
  have hEc : ContinuousOn E (Icc 0 h) :=
    (continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_tailMass hh hfc).sub continuousOn_const))).sub
      (continuousOn_postedRevenue hh hfc)
  obtain ⟨δ₁, hδ₁, hcl⟩ := Metric.continuousWithinAt_iff.1 (hEc v hv) (E v / 2) (half_pos hEv)
  have hnear : ∀ t ∈ Icc 0 h, |t - v| < δ₁ → E v / 2 ≤ E t := by
    intro t ht htv
    have := hcl ht (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  -- A touching point to the right of `v`.
  have touchR : ∃ t₂ ∈ Ioc v h, E t₂ = 0 := by
    by_contra hno
    push Not at hno
    have hposR : ∀ t ∈ Icc v h, 0 < E t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with he | hlt
      · rw [← he]
        exact hEv
      · exact lt_of_le_of_ne (hE0 t ⟨hv.1.trans ht.1, ht.2⟩) (hno t ⟨hlt, ht.2⟩).symm
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hv.2)
      (hEc.mono (Icc_subset_Icc hv.1 le_rfl))
    have hμ := hposR t₀ ht₀
    set μ := E t₀
    set r := min (δ₁ / 2) v with hrdef
    have hr : 0 < r := lt_min (half_pos hδ₁) hv0
    have hr1 : r ≤ δ₁ / 2 := min_le_left _ _
    have hr2 : r ≤ v := min_le_right _ _
    have hρ : q₀ < tailMass f (v - r) :=
      tailMass_lt_tailMass hfc hpos (by linarith) (by linarith) hv.2
    set ρ := tailMass f (v - r) - q₀
    have hδ : 0 < min (μ / 2) (min (E v / 2) (μ / 2 * ρ)) :=
      lt_min (half_pos hμ) (lt_min (half_pos hEv) (mul_pos (half_pos hμ) (sub_pos.2 hρ)))
    refine absurd (not_lt_of_tilt hh hfc hpos hf hq₀ (μ / 2)
      (min (μ / 2) (min (E v / 2) (μ / 2 * ρ))) (fun t ht ↦ ?_)) (not_le.2 hδ)
    have hd1 : min (μ / 2) (min (E v / 2) (μ / 2 * ρ)) ≤ μ / 2 := min_le_left _ _
    have hd2 : min (μ / 2) (min (E v / 2) (μ / 2 * ρ)) ≤ E v / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hd3 : min (μ / 2) (min (E v / 2) (μ / 2 * ρ)) ≤ μ / 2 * ρ :=
      (min_le_right _ _).trans (min_le_right _ _)
    change _ ≤ E t + μ / 2 * (tailMass f t - q₀)
    rcases le_or_gt v t with hvt | htv
    · have h1 : μ ≤ E t := hmin ⟨hvt, ht.2⟩
      have h3 := (hSI t ht).1
      have h4 : -(μ / 2) ≤ μ / 2 * (tailMass f t - q₀) := by nlinarith [hq₀.2]
      linarith
    · rcases le_or_gt (v - r) t with hrt | htr
      · have h1 := hnear t ht (by rw [abs_lt]; constructor <;> linarith)
        have h2 : q₀ ≤ tailMass f t := tailMass_le_tailMass hfc hpos ht.1 htv.le hv.2
        have : 0 ≤ μ / 2 * (tailMass f t - q₀) := mul_nonneg (half_pos hμ).le (sub_nonneg.2 h2)
        linarith
      · have h2 : tailMass f (v - r) < tailMass f t :=
          tailMass_lt_tailMass hfc hpos ht.1 htr (by linarith)
        have h1 := hE0 t ht
        have : μ / 2 * ρ ≤ μ / 2 * (tailMass f t - q₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (half_pos hμ).le
        linarith
  -- A touching point to the left of `v`.
  have touchL : ∃ t₁ ∈ Ico 0 v, E t₁ = 0 := by
    by_contra hno
    push Not at hno
    have hposL : ∀ t ∈ Icc 0 v, 0 < E t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with he | hlt
      · rw [he]
        exact hEv
      · exact lt_of_le_of_ne (hE0 t ⟨ht.1, ht.2.trans hv.2⟩) (hno t ⟨ht.1, hlt⟩).symm
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hv.1)
      (hEc.mono (Icc_subset_Icc le_rfl hv.2))
    have hμ := hposL t₀ ht₀
    set μ := E t₀
    set r := min (δ₁ / 2) (h - v) with hrdef
    have hr : 0 < r := lt_min (half_pos hδ₁) (sub_pos.2 hvh)
    have hr1 : r ≤ δ₁ / 2 := min_le_left _ _
    have hr2 : r ≤ h - v := min_le_right _ _
    have hρ : tailMass f (v + r) < q₀ :=
      tailMass_lt_tailMass hfc hpos hv.1 (by linarith) (by linarith)
    set ρ := q₀ - tailMass f (v + r)
    have hδ : 0 < min (μ / 2) (min (E v / 2) (μ / 2 * ρ)) :=
      lt_min (half_pos hμ) (lt_min (half_pos hEv) (mul_pos (half_pos hμ) (sub_pos.2 hρ)))
    refine absurd (not_lt_of_tilt hh hfc hpos hf hq₀ (-(μ / 2))
      (min (μ / 2) (min (E v / 2) (μ / 2 * ρ))) (fun t ht ↦ ?_)) (not_le.2 hδ)
    have hd1 : min (μ / 2) (min (E v / 2) (μ / 2 * ρ)) ≤ μ / 2 := min_le_left _ _
    have hd2 : min (μ / 2) (min (E v / 2) (μ / 2 * ρ)) ≤ E v / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hd3 : min (μ / 2) (min (E v / 2) (μ / 2 * ρ)) ≤ μ / 2 * ρ :=
      (min_le_right _ _).trans (min_le_right _ _)
    change _ ≤ E t + -(μ / 2) * (tailMass f t - q₀)
    rcases le_or_gt t v with htv | hvt
    · have h1 : μ ≤ E t := hmin ⟨ht.1, htv⟩
      have h3 := (hSI t ht).2
      have h4 : -(μ / 2) ≤ -(μ / 2) * (tailMass f t - q₀) := by nlinarith [hq₀.1]
      linarith
    · rcases le_or_gt t (v + r) with hrt | htr
      · have h1 := hnear t ht (by rw [abs_lt]; constructor <;> linarith)
        have h2 : tailMass f t ≤ q₀ := tailMass_le_tailMass hfc hpos hv.1 hvt.le ht.2
        have : 0 ≤ -(μ / 2) * (tailMass f t - q₀) := by nlinarith
        linarith
      · have h2 : tailMass f t < tailMass f (v + r) :=
          tailMass_lt_tailMass hfc hpos (by linarith) htr ht.2
        have h1 := hE0 t ht
        have : μ / 2 * ρ ≤ -(μ / 2) * (tailMass f t - q₀) := by nlinarith
        linarith
  obtain ⟨t₁, ht₁, hE₁⟩ := touchL
  obtain ⟨t₂, ht₂, hE₂⟩ := touchR
  have ht₁I : t₁ ∈ Icc 0 h := ⟨ht₁.1, ht₁.2.le.trans hv.2⟩
  have ht₂I : t₂ ∈ Icc 0 h := ⟨hv.1.trans ht₂.1.le, ht₂.2⟩
  -- The envelope meets the tangent line at both touching points.
  have hmeet : ∀ t ∈ Icc 0 h, E t = 0 →
      revenueEnvelope f h (tailMass f t) = c + D * (tailMass f t - q₀) := fun t ht hEt ↦
    le_antisymm (hCL _ (hSI t ht)) (by
      have := postedRevenue_le_revenueEnvelope hfc hpos hf ht
      simp only [hEdef] at hEt
      linarith)
  have hmeet₁ := hmeet t₁ ht₁I hE₁
  have hmeet₂ := hmeet t₂ ht₂I hE₂
  have hab : tailMass f t₂ < tailMass f t₁ :=
    tailMass_lt_tailMass hfc hpos ht₁.1 (ht₁.2.trans ht₂.1) ht₂.2
  have haI := hSI t₂ ht₂I
  have hbI := hSI t₁ ht₁I
  generalize ha : tailMass f t₂ = a at hmeet₂ hab haI
  generalize hb : tailMass f t₁ = b at hmeet₁ hab hbI
  -- Between the touching points the envelope is the tangent line.
  have hline : ∀ q ∈ Icc a b, revenueEnvelope f h q = c + D * (q - q₀) := by
    intro q hq
    refine le_antisymm (hCL q ⟨haI.1.trans hq.1, hq.2.trans hbI.2⟩) ?_
    have hba : 0 < b - a := sub_pos.2 hab
    have hconc := (concaveOn_revenueEnvelope hh hfc hpos hf).2 haI hbI
      (div_nonneg (sub_nonneg.2 hq.2) hba.le) (div_nonneg (sub_nonneg.2 hq.1) hba.le)
      (by rw [← add_div, div_eq_one_iff_eq hba.ne']; ring)
    have hq' : ((b - q) / (b - a)) • a + ((q - a) / (b - a)) • b = q := by
      simp only [smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hba.ne']
      ring
    rw [hq', smul_eq_mul, smul_eq_mul, hmeet₂, hmeet₁] at hconc
    refine le_trans (le_of_eq ?_) hconc
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hba.ne']
    ring
  -- Hence the envelope slope is `D` on a neighbourhood of `v`.
  have hslope : ∀ t ∈ Ioo t₁ t₂, envelopeIronedValue f h t = D := by
    intro t ht
    have ht0 : t ∈ Ioo 0 h := ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le ht₂.2⟩
    rw [envelopeIronedValue_of_mem ht0]
    have hSt : tailMass f t ∈ Ioo a b := by
      rw [← ha, ← hb]
      exact ⟨tailMass_lt_tailMass hfc hpos ht0.1.le ht.2 ht₂.2,
        tailMass_lt_tailMass hfc hpos ht₁.1 ht.1 ht0.2.le⟩
    have hL : HasDerivWithinAt (fun q ↦ c + D * (q - q₀)) D (Iio (tailMass f t))
        (tailMass f t) := by
      simpa using (((hasDerivAt_id' (tailMass f t)).sub_const q₀).const_mul D).const_add c
        |>.hasDerivWithinAt
    have hev : revenueEnvelope f h =ᶠ[𝓝[Iio (tailMass f t)] (tailMass f t)]
        fun q ↦ c + D * (q - q₀) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hSt.1) fun q hq ↦
        hline q ⟨hq.1.le, hq.2.le.trans hSt.2.le⟩
    exact (hL.congr_of_eventuallyEq hev (hline _ ⟨hSt.1.le, hSt.2.le⟩)).derivWithin
      (uniqueDiffWithinAt_Iio _)
  have hvD : envelopeIronedValue f h v = D := by
    rw [envelopeIronedValue_of_mem hvI]
  refine ⟨min (v - t₁) (t₂ - v), lt_min (sub_pos.2 ht₁.2) (sub_pos.2 ht₂.1), fun t _ ht ↦ ?_⟩
  rw [abs_lt] at ht
  rw [hvD]
  exact hslope t ⟨by linarith [min_le_left (v - t₁) (t₂ - v)],
    by linarith [min_le_right (v - t₁) (t₂ - v)]⟩

include hh hfc hpos in
/-- **Existence of ironing** (Myerson 1981, §6). For a normalized density continuous and positive
on `[0, h]`, the envelope ironed value is an ironed virtual value: for `0 < v < h` it is the left
derivative of the least concave majorant of the revenue curve at the tail mass `1 - F v`, and at
`v = 0` and `v = h` it is the infimum and the supremum of the slopes at interior quantiles. -/
theorem isIronedVirtualValue_envelopeIronedValue :
    IsIronedVirtualValue f h hf (envelopeIronedValue f h) where
  support_pos := hh
  density_pos := hpos
  monotoneOn := monotoneOn_envelopeIronedValue hh hfc hpos hf
  tail_le v hv := by
    rw [virtualTail_virtualValue_eq hh hfc hpos hf hv,
      virtualTail_envelopeIronedValue hh hfc hpos hf hv]
    exact postedRevenue_le_revenueEnvelope hfc hpos hf hv
  total_eq := by
    rw [virtualTail_envelopeIronedValue hh hfc hpos hf ⟨le_rfl, hh.le⟩,
      virtualTail_virtualValue_eq hh hfc hpos hf ⟨le_rfl, hh.le⟩, tailMass_zero,
      revenueEnvelope_one hh hfc hpos hf]
    simp [postedRevenue]
  locally_constant v hv hgap := by
    rw [virtualTail_virtualValue_eq hh hfc hpos hf hv,
      virtualTail_envelopeIronedValue hh hfc hpos hf hv] at hgap
    exact envelopeIronedValue_locally_constant hh hfc hpos hf hv hgap

include hh hfc hpos in
/-- **Existence of ironing.** Every normalized density continuous and positive on `[0, h]` has an
ironed virtual value. -/
theorem exists_isIronedVirtualValue : ∃ bar, IsIronedVirtualValue f h hf bar :=
  ⟨_, isIronedVirtualValue_envelopeIronedValue hh hfc hpos hf⟩

end Pooling

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
