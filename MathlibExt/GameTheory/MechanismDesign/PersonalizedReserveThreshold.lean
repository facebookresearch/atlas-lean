/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Threshold payments of a regular bidder dominate its virtual revenue

Let a bidder's value have a probability law `μ` with no mass on negative values
(`μ (Iio 0) = 0`) that is raw-regular (`IsRegular μ`: `revenueCurve μ` is concave on `(0, 1]`;
concavity alone does not give the support condition). Atoms, unbounded support and infinite mean
are allowed. The bidder faces a threshold `τ ≥ quantilePrice μ 1`, buys when its value is at
least `τ`, or when it exceeds `τ`, and pays `τ` when it buys. For either buying probability,
`s = μ.real (Ici τ)` or `s = μ.real (Ioi τ)`,

`limitAtZero R + ∫_0^s rightSlope R ≤ τ s`

(`limitAtZero_add_integral_le_mul_acceptProb`, `limitAtZero_add_integral_le_mul_Ioi`, both from
`limitAtZero_add_integral_le_mul`); the two values of `s` differ when `μ` has an atom at `τ`.
Here `R = revenueCurve μ`, `limitAtZero R` is its value at quantile `0+` and `rightSlope R` its
right derivative (the virtual value in quantile space). This is the single-bidder step of the
lower virtual-revenue inequality for the eager reserve auction. The term `limitAtZero R` is the
limiting revenue `lim_{q → 0+} R(q)` of ever higher posted prices. A finite price may attain it
or not: for the equal-revenue law of `1 / U` every price `p ≥ 1` earns exactly
`limitAtZero R = 1`, while for other laws the limit is approached without being attained.

The point is that such a law has no interior gaps: if `τ` were below the price of its own
quantile, the revenue curve would jump down just after that quantile, which concavity forbids
(`quantilePrice_le_of_forall_acceptProb_le`). At `s = 1` the proof uses the endpoint identity
`R(1) = limitAtZero R + ∫_0^1 rightSlope R` (`revenueCurve_one_eq`), which uses that `R` is left
continuous at `1` (`tendsto_revenueCurve_one`). The threshold is required to be at least the bottom
`quantilePrice μ 1` of the support; reserves at least the monopoly price satisfy this.
-/

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Quantile prices below a cutoff.** Let `μ` be a probability law with no mass on negative
values. If every price strictly above `τ` sells with probability at most `s`, and `s < q ≤ 1`,
then the price of quantile `q` is at most `τ`: `quantilePrice μ q ≤ τ`. -/
theorem quantilePrice_le_of_lt (h0 : μ (Iio 0) = 0) {τ s q : ℝ}
    (hτ : ∀ w, τ < w → acceptProb μ w ≤ s) (hsq : s < q) (hq1 : q ≤ 1) :
    quantilePrice μ q ≤ τ := by
  refine csSup_le ⟨0, zero_mem_setOf_le_acceptProb h0 hq1⟩ fun v hv => ?_
  by_contra hvτ
  push Not at hvτ
  have := hτ v hvτ
  have : q ≤ acceptProb μ v := hv
  linarith

theorem revenueCurve_nonneg_of_mem (h0 : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    0 ≤ revenueCurve μ q :=
  mul_nonneg hq.1.le (quantilePrice_nonneg h0 hq.1 hq.2)

omit [IsProbabilityMeasure μ] in
/-- For a measure whose raw revenue curve is concave on `(0, 1]` (`IsRegular μ`; no
normalization is needed), the curve is continuous on the open interval `(0, 1)`. Nothing is
claimed at `0` or `1`. -/
theorem continuousOn_revenueCurve_Ioo (hreg : IsRegular μ) :
    ContinuousOn (revenueCurve μ) (Ioo 0 1) := by
  have := ConcaveOn.continuousOn_interior hreg
  rwa [interior_Ioc] at this

/-- **No interior gaps.** Let `μ` be a raw-regular probability law with no mass on negative
values and `s ∈ (0, 1)`. If every price strictly above `τ` sells with probability at most `s`,
then the price of quantile `s` itself is at most `τ`: `quantilePrice μ s ≤ τ`. -/
theorem quantilePrice_le_of_forall_acceptProb_le (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    {τ s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hτ : ∀ w, τ < w → acceptProb μ w ≤ s) :
    quantilePrice μ s ≤ τ := by
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousWithinAt (revenueCurve μ) (Ioi s) s :=
    ((continuousOn_revenueCurve_Ioo hreg).continuousAt (Ioo_mem_nhds hs.1 hs.2)).continuousWithinAt
  have hlim : Tendsto (fun q => revenueCurve μ q - q * τ) (𝓝[>] s)
      (𝓝 (revenueCurve μ s - s * τ)) :=
    hcont.tendsto.sub ((continuous_id.mul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  have hev : ∀ᶠ q in 𝓝[>] s, revenueCurve μ q - q * τ ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hs.2] with q hq
    have := quantilePrice_le_of_lt h0 hτ hq.1 hq.2.le
    have hq0 : 0 < q := hs.1.trans hq.1
    rw [revenueCurve]
    nlinarith
  have hle := le_of_tendsto hlim hev
  rw [revenueCurve] at hle
  nlinarith [hs.1]

/-- **Left continuity at `1`.** For a probability law `μ` with no mass on negative values,
`revenueCurve μ q` tends to `revenueCurve μ 1` as `q` increases to `1`. Regularity is not used.
The proof goes through the convergence of `quantilePrice μ q` to `quantilePrice μ 1`, which is
not part of the statement. -/
theorem tendsto_revenueCurve_one (h0 : μ (Iio 0) = 0) :
    Tendsto (revenueCurve μ) (𝓝[<] 1) (𝓝 (revenueCurve μ 1)) := by
  set a := quantilePrice μ 1 with ha
  have hP : Tendsto (quantilePrice μ) (𝓝[<] 1) (𝓝 a) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlt : acceptProb μ (a + ε / 2) < 1 := by
      by_contra hc
      push Not at hc
      have h := le_csSup (bddAbove_setOf_le_acceptProb (μ := μ) one_pos)
        (show a + ε / 2 ∈ {v | (1 : ℝ) ≤ acceptProb μ v} from hc)
      change a + ε / 2 ≤ quantilePrice μ 1 at h
      linarith
    refine ⟨1 - acceptProb μ (a + ε / 2), by linarith, fun q hq hdist => ?_⟩
    have hq1 : q < 1 := hq
    rw [Real.dist_eq, abs_lt] at hdist
    rw [Real.dist_eq, abs_lt]
    have hqgt : acceptProb μ (a + ε / 2) < q := by linarith [hdist.1]
    have hq0 : 0 < q := lt_of_le_of_lt (acceptProb_nonneg _) hqgt
    have hup : quantilePrice μ q ≤ a + ε / 2 :=
      quantilePrice_le_of_lt h0 (fun w hw => acceptProb_antitone hw.le) hqgt hq1.le
    have hdown : a ≤ quantilePrice μ q :=
      csSup_le_csSup (bddAbove_setOf_le_acceptProb hq0)
        ⟨0, zero_mem_setOf_le_acceptProb h0 le_rfl⟩ (fun v hv => le_trans hq1.le hv)
    constructor <;> linarith
  have h1 : revenueCurve μ 1 = a := by rw [revenueCurve, one_mul]
  rw [h1]
  have hid : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h2 := hid.mul hP
  rw [one_mul] at h2
  exact h2

/-- **Endpoint identity.** For a raw-regular probability law `μ` with no mass on negative values,
`revenueCurve μ 1 = limitAtZero (revenueCurve μ) + ∫_0^1 rightSlope (revenueCurve μ)`. -/
theorem revenueCurve_one_eq (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) :
    revenueCurve μ 1 = limitAtZero (revenueCurve μ) +
      ∫ q in (0 : ℝ)..1, rightSlope (revenueCurve μ) q := by
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve μ x := fun x hx =>
    revenueCurve_nonneg_of_mem h0 hx
  have hprim := (continuousOn_primitive_rightSlope hreg hnn) 1 ⟨zero_le_one, le_rfl⟩
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
  have hprim' : Tendsto (fun s => limitAtZero (revenueCurve μ) +
      ∫ q in (0 : ℝ)..s, rightSlope (revenueCurve μ) q) (𝓝[<] 1)
      (𝓝 (limitAtZero (revenueCurve μ) + ∫ q in (0 : ℝ)..1, rightSlope (revenueCurve μ) q)) :=
    tendsto_const_nhds.add ((hprim.tendsto).mono_left (nhdsWithin_le_iff.mpr hmem))
  refine tendsto_nhds_unique (tendsto_revenueCurve_one h0) (hprim'.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  exact (eq_limitAtZero_add_integral hreg hnn hs.1 hs.2).symm

/-- **Threshold payment versus virtual revenue.** Let `μ` be a raw-regular probability law with
no mass on negative values and `τ ≥ quantilePrice μ 1`. Let `s ∈ [0, 1]` be such that every price
strictly above `τ` sells with probability at most `s`, and `s ≤ acceptProb μ τ = μ.real (Ici τ)`.
Then `limitAtZero R + ∫_0^s rightSlope R ≤ τ * s` for `R = revenueCurve μ`. The tail masses
`μ.real (Ici τ)` and `μ.real (Ioi τ)` both satisfy the conditions on `s`
(`limitAtZero_add_integral_le_mul_acceptProb`, `limitAtZero_add_integral_le_mul_Ioi`). -/
theorem limitAtZero_add_integral_le_mul (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {τ s : ℝ}
    (hτ1 : quantilePrice μ 1 ≤ τ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hτ : ∀ w, τ < w → acceptProb μ w ≤ s) (hsτ : s ≤ acceptProb μ τ) :
    limitAtZero (revenueCurve μ) + ∫ q in (0 : ℝ)..s, rightSlope (revenueCurve μ) q ≤ τ * s := by
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve μ x := fun x hx =>
    revenueCurve_nonneg_of_mem h0 hx
  rcases eq_or_lt_of_le hs.1 with h | hs0
  · -- `s = 0`: no price above `τ` sells, so the revenue curve tends to `0`.
    subst h
    rw [intervalIntegral.integral_same, add_zero, mul_zero]
    have hlim := tendsto_limitAtZero hreg hnn
    have hup : Tendsto (fun q : ℝ => q * τ) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun q : ℝ => q * τ) (𝓝 0) (𝓝 (0 * τ)) := tendsto_id.mul_const τ
      rw [zero_mul] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    refine le_of_tendsto_of_tendsto hlim hup ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    rw [revenueCurve]
    exact mul_le_mul_of_nonneg_left (quantilePrice_le_of_lt h0 hτ hq.1 hq.2.le) hq.1.le
  rcases eq_or_lt_of_le hs.2 with h | hs1
  · -- `s = 1`: `τ` is the bottom of the support.
    subst h
    have hτeq : τ = quantilePrice μ 1 := le_antisymm
      (le_csSup (bddAbove_setOf_le_acceptProb one_pos) (show 1 ≤ acceptProb μ τ from hsτ)) hτ1
    rw [← revenueCurve_one_eq h0 hreg, revenueCurve, hτeq]
    ring_nf
    exact le_rfl
  · -- `0 < s < 1`: no interior gap.
    rw [← eq_limitAtZero_add_integral hreg hnn hs0 hs1, revenueCurve, mul_comm τ]
    exact mul_le_mul_of_nonneg_left
      (quantilePrice_le_of_forall_acceptProb_le h0 hreg ⟨hs0, hs1⟩ hτ) hs0.le

/-- **Threshold bound, value at least `τ`.** Let `μ` be a raw-regular probability law with no
mass on negative values and `τ ≥ quantilePrice μ 1`. With `s = acceptProb μ τ = μ.real (Ici τ)`
and `R = revenueCurve μ`, `limitAtZero R + ∫_0^s rightSlope R ≤ τ * s`. -/
theorem limitAtZero_add_integral_le_mul_acceptProb (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    {τ : ℝ} (hτ1 : quantilePrice μ 1 ≤ τ) :
    limitAtZero (revenueCurve μ) +
        ∫ q in (0 : ℝ)..acceptProb μ τ, rightSlope (revenueCurve μ) q ≤ τ * acceptProb μ τ :=
  limitAtZero_add_integral_le_mul h0 hreg hτ1 ⟨acceptProb_nonneg τ, acceptProb_le_one τ⟩
    (fun _ hw => acceptProb_antitone hw.le) le_rfl

/-- **Threshold bound, value above `τ`.** Let `μ` be a raw-regular probability law with no mass
on negative values and `τ ≥ quantilePrice μ 1`. With `s = μ.real (Ioi τ)` and
`R = revenueCurve μ`, `limitAtZero R + ∫_0^s rightSlope R ≤ τ * s`. When `μ` has an atom at
`τ`, this `s` is smaller than the one in `limitAtZero_add_integral_le_mul_acceptProb`. -/
theorem limitAtZero_add_integral_le_mul_Ioi (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    {τ : ℝ} (hτ1 : quantilePrice μ 1 ≤ τ) :
    limitAtZero (revenueCurve μ) +
        ∫ q in (0 : ℝ)..μ.real (Ioi τ), rightSlope (revenueCurve μ) q ≤ τ * μ.real (Ioi τ) :=
  limitAtZero_add_integral_le_mul h0 hreg hτ1 ⟨measureReal_nonneg, measureReal_le_one⟩
    (fun _ hw => measureReal_mono (Ici_subset_Ioi.mpr hw)) (measureReal_mono Ioi_subset_Ici_self)

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
