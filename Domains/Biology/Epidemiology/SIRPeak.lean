/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Peak prevalence and peak time of the SIR epidemic

For a positive-seed solution of the normalized Kermack–McKendrick SIR model in the
initially growing regime, infectious prevalence attains its global maximum exactly when
susceptibility equals the inverse reproduction number. The cumulative infectious time
`τ` linearizes the dynamics: in this time coordinate the compartments are explicit
exponential and affine functions, and the peak time is the integral of the reciprocal
transformed prevalence. The small-seed peak height is a function of `R₀` alone.

## Main results

* `Domains.Biology.Epidemiology.SIRPeak.peak_and_timeChange`: peak height, linearizing time
  change, peak time, and the small-seed limit.

## References

* M. Sadeghi, J. M. Greene and E. D. Sontag, "Universal features of epidemic models
  under social distancing guidelines", Annual Reviews in Control 51 (2021), 426–440,
  Appendix A, equations (33)–(41), https://doi.org/10.1016/j.arcontrol.2021.04.004.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SIRPeak

open Filter MeasureTheory Set
open scoped Topology
open MathlibExt.Biology.Epidemiology.SIR

/-- Constancy on `[0, ∞)` from zero right-derivative within `Ici 0`. -/
private theorem eq_of_zero_derivWithin_Ici {F : ℝ → ℝ}
    (hF : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt F 0 (Ici 0) x)
    {t : ℝ} (ht : 0 ≤ t) : F t = F 0 := by
  apply constant_of_has_deriv_right_zero (a := 0) (b := t) _ _ t ⟨ht, le_rfl⟩
  · intro x hx
    exact ((hF x (Icc_subset_Ici_self hx)).continuousWithinAt).mono Icc_subset_Ici_self
  · intro x hx
    apply (hF x (mem_Ici.mpr hx.1)).mono
    exact Ici_subset_Ici.mpr hx.1

/-- FTC-1 for functions continuous on `Ici 0`: the primitive has the right
derivative within `Ici 0` at every `t ≥ 0`. -/
private theorem hasDerivWithinAt_intervalIntegral_Ici {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∫ s in 0..u, f s) (f t) (Ici 0) t := by
  have hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    apply hf.mono
    intro x hx
    rw [uIcc_of_le ht] at hx
    exact Icc_subset_Ici_self hx
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hmeas : StronglyMeasurableAtFilter f (𝓝[Ioi 0] 0) volume :=
      (hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0
    have hcw : ContinuousWithinAt f (Ioi 0) 0 :=
      (hf 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
      (hInt 0 le_rfl) hmeas hcw
  · have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hf.mono Ioi_subset_Ici_self) t hpos
    have hcont : ContinuousAt f t :=
      (hf t (mem_Ici.mpr ht)).continuousAt (mem_of_superset (Ioi_mem_nhds hpos) Ioi_subset_Ici_self)
    have hAt : HasStrictDerivAt (fun u => ∫ s in 0..u, f s) (f t) t :=
      intervalIntegral.integral_hasStrictDerivAt_right (hInt t ht) hmeas hcont
    exact hAt.hasDerivAt.hasDerivWithinAt

/-- **Peak prevalence and peak time of the normalized SIR epidemic.** For a positive-seed
solution in the initially growing regime, infectious prevalence attains its global maximum
on nonnegative times precisely when susceptibility equals the inverse reproduction number.
Its peak height is `I(0) + S(0) - R₀⁻¹ * (1 + log (R₀ * S(0)))`.

The cumulative infectious time `τ(t) = ∫₀ᵗ I(s) ds` has derivative `I(t)` on nonnegative times
(right derivative at zero) and range
`[0, τ∞)`, where `τ∞ = ∫₀∞ I(s) ds` is finite. The improper integral is represented by
an integrable set integral together with convergence of the truncated integrals.
In this time coordinate the compartments have the explicit exponential and affine formulas
below and solve `dS/dτ = -β S`, `dI/dτ = β S - γ`, `dR/dτ = γ`.
The inverse time is the integral of the reciprocal transformed infectious prevalence;
the peak is at `τp = log (R₀ * S(0)) / β` and physical time `time τp`.

The small-seed approximation is stated as convergence of the peak-height formula along
positive, initially growing initial data with susceptibility tending to one and infectious
prevalence tending to zero; no zero-seed epidemic is assumed. The initial removed fraction
for these data is `1 - s₀ n - i₀ n`. Positivity and integrability are conclusions.
The conserved quantity is supplied by `IsSolution.susceptible_mul_exp_eq`.

Source: M. Sadeghi, J. M. Greene and E. D. Sontag, "Universal features of epidemic models
under social distancing guidelines", Annual Reviews in Control 51 (2021), 426–440,
Appendix A, equations (33)–(41), https://doi.org/10.1016/j.arcontrol.2021.04.004. -/
public theorem peak_and_timeChange (β γ : ℝ) (S I R : ℝ → ℝ)
    (hsol : IsSolution β γ 1 S I R) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (htotal : S 0 + I 0 + R 0 = 1)
    (hgrow : (β / γ)⁻¹ < S 0) :
    let R₀ := β / γ
    let τ : ℝ → ℝ := fun t => ∫ s in 0..t, I s
    let τEnd : ℝ := ∫ s in Ici (0 : ℝ), I s
    let σ : ℝ → ℝ := fun u => S 0 * Real.exp (-β * u)
    let ι : ℝ → ℝ := fun u => I 0 + S 0 * (1 - Real.exp (-β * u)) - γ * u
    let ρ : ℝ → ℝ := fun u => R 0 + γ * u
    let time : ℝ → ℝ := fun u => ∫ v in 0..u, (ι v)⁻¹
    let τp := Real.log (R₀ * S 0) / β
    IntegrableOn I (Ici 0) ∧
      0 < τEnd ∧ Tendsto τ atTop (𝓝 τEnd) ∧
      τ 0 = 0 ∧ (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt τ (I t) (Ici 0) t) ∧
      StrictMonoOn τ (Ici 0) ∧ τ '' Ici 0 = Ico 0 τEnd ∧
      (∀ t ∈ Ici (0 : ℝ),
        0 < S t ∧ 0 < I t ∧
        S t = σ (τ t) ∧ I t = ι (τ t) ∧ R t = ρ (τ t) ∧ time (τ t) = t) ∧
      (∀ u ∈ Ico 0 τEnd,
        0 < ι u ∧ IntervalIntegrable (fun v => (ι v)⁻¹) volume 0 u ∧
        0 ≤ time u ∧ τ (time u) = u ∧
        S (time u) = σ u ∧ I (time u) = ι u ∧ R (time u) = ρ u ∧
        HasDerivWithinAt (S ∘ time) (-β * σ u) (Ico 0 τEnd) u ∧
        HasDerivWithinAt (I ∘ time) (β * σ u - γ) (Ico 0 τEnd) u ∧
        HasDerivWithinAt (R ∘ time) γ (Ico 0 τEnd) u) ∧
      (∃ tp : ℝ, 0 < tp ∧
        IsMaxOn I (Ici 0) tp ∧ S tp = R₀⁻¹ ∧
        I tp = I 0 + S 0 - R₀⁻¹ * (1 + Real.log (R₀ * S 0)) ∧
        τp ∈ Ico 0 τEnd ∧ τ tp = τp ∧ tp = time τp ∧
        (∀ t ∈ Ici (0 : ℝ), IsMaxOn I (Ici 0) t ↔ S t = R₀⁻¹)) ∧
      (∀ s₀ i₀ : ℕ → ℝ,
        (∀ n, 0 < s₀ n ∧ 0 < i₀ n ∧ R₀⁻¹ < s₀ n) →
        Tendsto s₀ atTop (𝓝 1) → Tendsto i₀ atTop (𝓝 0) →
        Tendsto (fun n => i₀ n + s₀ n - R₀⁻¹ * (1 + Real.log (R₀ * s₀ n)))
          atTop (𝓝 (1 - R₀⁻¹ * (1 + Real.log R₀)))) := by
  intro R₀ τ τEnd σ ι ρ time τp
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hR₀ : 0 < R₀ := by
    have hR₀e : R₀ = β / γ := rfl
    rw [hR₀e]
    exact div_pos hβ hγ
  have hS₀ne : S 0 ≠ 0 := ne_of_gt hS₀
  have hScont : ContinuousOn S (Ici 0) := fun x hx =>
    ((hsol.hasDerivAt_susceptible x hx).continuousAt).continuousWithinAt
  have hIcont : ContinuousOn I (Ici 0) := fun x hx =>
    ((hsol.hasDerivAt_infected x hx).continuousAt).continuousWithinAt
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt τ (I t) (Ici 0) t := by
    intro t ht
    exact hasDerivWithinAt_intervalIntegral_Ici hIcont ht
  have hτcont : ContinuousOn τ (Ici 0) := fun x hx => (hτderiv x hx).continuousWithinAt
  have hRform : ∀ t ∈ Ici (0 : ℝ), R t = R 0 + γ * τ t := by
    intro t ht
    have hF : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => R s - γ * τ s) 0 (Ici 0) x := by
      intro x hx
      have hR : HasDerivWithinAt R (γ * I x) (Ici 0) x :=
        (hsol.hasDerivAt_removed x hx).hasDerivWithinAt
      have hτ := hτderiv x hx
      have h := hR.sub (hτ.const_mul γ)
      convert h using 1
      ring
    have h := eq_of_zero_derivWithin_Ici hF ht
    have h2 : R t - γ * τ t = R 0 - γ * τ 0 := h
    rw [hτ0, mul_zero, sub_zero] at h2
    linarith
  have hSpos : ∀ t ∈ Ici (0 : ℝ), 0 < S t := by
    intro t ht
    have h := hsol.susceptible_mul_exp_eq hγne ht
    have hpos : 0 < S 0 * Real.exp (β / γ * R 0 / 1) := mul_pos hS₀ (Real.exp_pos _)
    rw [← h] at hpos
    exact pos_of_mul_pos_left hpos (le_of_lt (Real.exp_pos _))
  have hσ_eq : ∀ u : ℝ, σ u = S 0 * Real.exp (-β * u) := fun u => rfl
  have hι_eq : ∀ u : ℝ, ι u = I 0 + S 0 * (1 - Real.exp (-β * u)) - γ * u :=
    fun u => rfl
  have hSform : ∀ t ∈ Ici (0 : ℝ), S t = σ (τ t) := by
    intro t ht
    have h := hsol.susceptible_mul_exp_eq hγne ht
    have hE1 : Real.exp (β / γ * R t / 1) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hSt : S t = S 0 * Real.exp (β / γ * R 0 / 1) / Real.exp (β / γ * R t / 1) := by
      rw [← h, mul_div_cancel_right₀ _ hE1]
    have hexp : β / γ * R 0 / 1 - β / γ * R t / 1 = -β * τ t := by
      rw [hRform t ht]
      field_simp
      ring
    rw [hSt, mul_div_assoc, ← Real.exp_sub, hexp, hσ_eq]
  have hIform : ∀ t ∈ Ici (0 : ℝ), I t = ι (τ t) := by
    intro t ht
    have htot := hsol.total_eq ht
    have hSform' : S t = S 0 * Real.exp (-β * τ t) := by rw [hSform t ht]
    have key : I 0 + S 0 * (1 - Real.exp (-β * τ t)) - γ * τ t
        = I 0 + (S 0 - S t) - (R t - R 0) := by rw [hSform', hRform t ht]; ring
    rw [hι_eq, key]
    linarith [htot, htotal]
  have hRform' : ∀ t ∈ Ici (0 : ℝ), R t = ρ (τ t) := by
    intro t ht
    rw [hRform t ht]
  -- Positivity of I via integrating factor: I t * Real.exp (∫₀ᵗ (γ - β S)) is constant.
  have hIpos : ∀ t ∈ Ici (0 : ℝ), 0 < I t := by
    have hScont' : ContinuousOn (fun s => γ - β * S s) (Ici 0) :=
      continuousOn_const.sub (continuousOn_const.mul hScont)
    have hAderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u => ∫ s in 0..u, (γ - β * S s)) (γ - β * S x) (Ici 0) x :=
      fun x hx => hasDerivWithinAt_intervalIntegral_Ici hScont' hx
    have hΨ : ∀ t ∈ Ici (0 : ℝ), I t * Real.exp (∫ s in 0..t, (γ - β * S s)) = I 0 := by
      intro t ht
      have hF : ∀ x ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun s => I s * Real.exp (∫ u in 0..s, (γ - β * S u))) 0 (Ici 0) x := by
        intro x hx
        have hI : HasDerivWithinAt I (β * S x * I x / 1 - γ * I x) (Ici 0) x :=
          (hsol.hasDerivAt_infected x hx).hasDerivWithinAt
        have hA := hAderiv x hx
        have hexp := hA.exp
        have h := hI.mul hexp
        convert h using 1
        ring
      have h := eq_of_zero_derivWithin_Ici hF ht
      have h2 : I t * Real.exp (∫ s in 0..t, (γ - β * S s))
          = I 0 * Real.exp (∫ s in 0..0, (γ - β * S s)) := h
      simpa using h2
    intro t ht
    have hpos : 0 < I t * Real.exp (∫ s in 0..t, (γ - β * S s)) := by
      rw [hΨ t ht]
      exact hI₀
    exact pos_of_mul_pos_left hpos (le_of_lt (Real.exp_pos _))
  -- Interval integrability of I on nonnegative intervals.
  have hIint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable I volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    apply hIcont.mono
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact mem_Ici.mpr (ha.trans hx.1)
  -- Strict monotonicity of τ.
  have hτmono : StrictMonoOn τ (Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hIint 0 a le_rfl ha0) (hIint a b ha0 (le_of_lt hab))
    have hpos : 0 < ∫ x in a..b, I x :=
      intervalIntegral.integral_pos hab
        (hIcont.mono (fun x hx => mem_Ici.mpr (ha0.trans hx.1)))
        (fun x hx => le_of_lt (hIpos x (mem_Ici.mpr (le_of_lt (ha0.trans_lt hx.1)))))
        ⟨b, right_mem_Icc.mpr (le_of_lt hab), hIpos b hb⟩
    have hτa : τ a = ∫ x in 0..a, I x := rfl
    have hτb : τ b = ∫ x in 0..b, I x := rfl
    rw [hτa, hτb, ← hsplit]
    linarith
  -- τ is bounded above.
  have hτbound : ∀ t ∈ Ici (0 : ℝ), τ t < (S 0 + I 0) / γ := by
    intro t ht
    have htot := hsol.total_eq ht
    have hSI : 0 < S t + I t := add_pos (hSpos t ht) (hIpos t ht)
    have hR1 : R t < 1 := by linarith [htot, htotal]
    have h1 : γ * τ t < S 0 + I 0 := by linarith [hR1, hRform t ht, htotal]
    rw [lt_div_iff₀ hγ]
    linarith
  -- Integrability on Ioi 0, hence on Ici 0.
  have hIntIoi : IntegrableOn I (Ioi 0) volume := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded ((S 0 + I 0) / γ) 0 _ tendsto_id _
    · intro t
      simp only [id_eq]
      by_cases ht : 0 ≤ t
      · have hcc : IntegrableOn I (Icc 0 t) volume :=
          (hIcont.mono Icc_subset_Ici_self).integrableOn_Icc
        exact hcc.mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (fun h => ht (le_of_lt h))]
        exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [id_eq] at ht ⊢
      have hcongr : (∫ x in 0..t, ‖I x‖ ∂volume) = ∫ x in 0..t, I x ∂volume := by
        rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
        apply setIntegral_congr_ae measurableSet_Ioc
        apply ae_of_all
        intro x hx
        have hx0 : 0 < x := (mem_Ioc.mp hx).1
        have hnn : 0 ≤ I x := le_of_lt (hIpos x (mem_Ici.mpr (le_of_lt hx0)))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hcongr]
      have hτt : (∫ x in 0..t, I x ∂volume) = τ t := rfl
      rw [hτt]
      exact le_of_lt (hτbound t (mem_Ici.mpr ht))
  have hInt : IntegrableOn I (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIntIoi
  -- τ tends to τEnd.
  have hτEnd_eq : τEnd = ∫ s in Ici (0 : ℝ), I s := rfl
  have hτlim : Tendsto τ atTop (𝓝 τEnd) := by
    have h := intervalIntegral_tendsto_integral_Ioi (f := I) (μ := volume) (b := fun t => t) 0
      hIntIoi tendsto_id
    have hIoi : (∫ x in Ioi (0 : ℝ), I x ∂volume) = τEnd := by
      rw [hτEnd_eq, integral_Ici_eq_integral_Ioi]
    rw [hIoi] at h
    exact h
  -- τEnd is positive.
  have hτEnd_pos : 0 < τEnd := by
    have h1mem : (1 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr zero_le_one
    have hle : τ 1 ≤ τEnd := by
      apply ge_of_tendsto hτlim
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact hτmono.monotoneOn h1mem (mem_Ici.mpr (zero_le_one.trans ht)) ht
    have h01 : τ 0 < τ 1 :=
      hτmono (mem_Ici.mpr le_rfl) h1mem zero_lt_one
    rw [hτ0] at h01
    linarith
  -- Every value is eventually exceeded: τ t < τEnd.
  have hτlt : ∀ t ∈ Ici (0 : ℝ), τ t < τEnd := by
    intro t ht
    have ht1 : t + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (add_nonneg (mem_Ici.mp ht) zero_le_one)
    have hlt : τ t < τ (t + 1) := hτmono ht ht1 (lt_add_one t)
    have hle : τ (t + 1) ≤ τEnd := by
      apply ge_of_tendsto hτlim
      filter_upwards [eventually_ge_atTop (t + 1)] with s hs
      exact hτmono.monotoneOn ht1 (mem_Ici.mpr ((mem_Ici.mp ht1).trans hs)) hs
    linarith
  -- Range of τ.
  have hτrange : τ '' Ici 0 = Ico 0 τEnd := by
    apply Set.eq_of_subset_of_subset
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := hu
      refine ⟨?_, hτlt t ht⟩
      have h := hτmono.monotoneOn (mem_Ici.mpr le_rfl) ht (mem_Ici.mp ht)
      rw [hτ0] at h
      exact h
    · intro u hu
      obtain ⟨hu0, huE⟩ := mem_Ico.mp hu
      have hex : ∃ T : ℝ, 0 ≤ T ∧ u < τ T := by
        have h1 := hτlim.eventually (Ioi_mem_nhds huE)
        have h2 := eventually_ge_atTop (0 : ℝ)
        obtain ⟨T, hT1, hT2⟩ := (h1.and h2).exists
        exact ⟨T, hT2, hT1⟩
      obtain ⟨T, hT0, huT⟩ := hex
      have hmem : u ∈ Icc (τ 0) (τ T) := ⟨by rw [hτ0]; exact hu0, le_of_lt huT⟩
      have hIVT := intermediate_value_Icc hT0 (hτcont.mono Icc_subset_Ici_self) hmem
      obtain ⟨t, htIcc, hteq⟩ := hIVT
      exact ⟨t, Icc_subset_Ici_self htIcc, hteq⟩
  -- Continuity of the transformed compartments (explicit lambdas).
  have hιcont : Continuous fun u => I 0 + S 0 * (1 - Real.exp (-β * u)) - γ * u :=
    (continuous_const.add
      (continuous_const.mul
        (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).sub
      (continuous_const.mul continuous_id)
  -- Derivatives of the transformed compartments.
  have hσderiv : ∀ u : ℝ, HasDerivAt (fun u => S 0 * Real.exp (-β * u))
      (-β * (S 0 * Real.exp (-β * u))) u := by
    intro u
    have h1 : HasDerivAt (fun u => -β * u) (-β * 1) u := (hasDerivAt_id u).const_mul (-β)
    have h2 : HasDerivAt (fun u => Real.exp (-β * u)) (Real.exp (-β * u) * (-β * 1)) u :=
      h1.exp
    have h3 := h2.const_mul (S 0)
    convert h3 using 1
    ring
  have hιderiv : ∀ u : ℝ, HasDerivAt (fun u => I 0 + S 0 * (1 - Real.exp (-β * u)) - γ * u)
      (β * (S 0 * Real.exp (-β * u)) - γ) u := by
    intro u
    have h1 : HasDerivAt (fun u => -β * u) (-β) u := by
      simpa using (hasDerivAt_id u).const_mul (-β)
    have hexp : HasDerivAt (fun u => Real.exp (-β * u)) (Real.exp (-β * u) * -β) u :=
      (Real.hasDerivAt_exp (-β * u)).comp u h1
    have hsub : HasDerivAt (fun u => 1 - Real.exp (-β * u)) (0 - Real.exp (-β * u) * -β) u :=
      (hasDerivAt_const u 1).sub hexp
    have hmul : HasDerivAt (fun u => S 0 * (1 - Real.exp (-β * u)))
        (S 0 * (0 - Real.exp (-β * u) * -β)) u := hsub.const_mul (S 0)
    have hadd := (hasDerivAt_const u (I 0)).add hmul
    have hγu : HasDerivAt (fun u => γ * u) (γ * 1) u := (hasDerivAt_id u).const_mul γ
    have h := hadd.sub hγu
    convert h using 1
    ring
  have hρderiv : ∀ u : ℝ, HasDerivAt (fun u => R 0 + γ * u) γ u := by
    intro u
    have hγu : HasDerivAt (fun u => γ * u) (γ * 1) u := (hasDerivAt_id u).const_mul γ
    have h := (hasDerivAt_const u (R 0)).add hγu
    convert h using 1
    ring
  -- Positivity of ι on the range.
  have hιpos : ∀ u ∈ Ico (0 : ℝ) τEnd, 0 < ι u := by
    intro u hu
    have hmem : u ∈ τ '' Ici 0 := by rw [hτrange]; exact hu
    obtain ⟨t, ht, hteq⟩ := hmem
    rw [← hteq, ← hIform t ht]
    exact hIpos t ht
  have hgcont : ContinuousOn (fun v => (ι v)⁻¹) (Ico 0 τEnd) :=
    hιcont.continuousOn.inv₀ (fun x hx => ne_of_gt (hιpos x hx))
  have hgIoo : ContinuousOn (fun v => (ι v)⁻¹) (Ioo 0 τEnd) :=
    hgcont.mono (fun x hx => ⟨(mem_Ioo.mp hx).1.le, (mem_Ioo.mp hx).2⟩)
  have htime0 : time 0 = 0 := intervalIntegral.integral_same
  -- Derivative of time within Ici 0.
  have htimederiv : ∀ u ∈ Ico (0 : ℝ) τEnd,
      HasDerivWithinAt time ((ι u)⁻¹) (Ici 0) u := by
    intro u hu
    obtain ⟨hu0, huE⟩ := mem_Ico.mp hu
    rcases eq_or_lt_of_le hu0 with rfl | hpos
    · have hι0 : ι 0 ≠ 0 := by
        have hι0e : ι 0 = I 0 := by
          have h : ι 0 = I 0 + S 0 * (1 - Real.exp (-β * 0)) - γ * 0 := rfl
          rw [h]
          simp
        rw [hι0e]
        exact ne_of_gt hI₀
      have hInt0 : IntervalIntegrable (fun v => (ι v)⁻¹) volume 0 0 := by
        apply ContinuousOn.intervalIntegrable
        apply hgcont.mono
        intro x hx
        rw [uIcc_of_le le_rfl] at hx
        have hx0 : x = 0 := le_antisymm hx.2 hx.1
        rw [hx0]
        exact ⟨le_rfl, hτEnd_pos⟩
      have hmeasIoo : StronglyMeasurableAtFilter (fun v => (ι v)⁻¹) (𝓝[Ioo 0 τEnd] 0) volume :=
        hgIoo.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioo 0
      have hfilter : 𝓝[Ioo 0 τEnd] (0 : ℝ) = 𝓝[Ioi 0] 0 := by
        rw [← Ioi_inter_Iio]
        exact (nhdsWithin_restrict' (Ioi 0) (Iio_mem_nhds hτEnd_pos)).symm
      have hmeas : StronglyMeasurableAtFilter (fun v => (ι v)⁻¹) (𝓝[Ioi 0] 0) volume := by
        rw [← hfilter]
        exact hmeasIoo
      have hcw : ContinuousWithinAt (fun v => (ι v)⁻¹) (Ioi 0) 0 :=
        ((hιcont.continuousAt).inv₀ hι0).continuousWithinAt
      exact intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
        hInt0 hmeas hcw
    · have hInt : IntervalIntegrable (fun v => (ι v)⁻¹) volume 0 u := by
        apply ContinuousOn.intervalIntegrable
        apply hgcont.mono
        intro x hx
        rw [uIcc_of_le hu0] at hx
        exact ⟨hx.1, lt_of_le_of_lt hx.2 huE⟩
      have hmeas : StronglyMeasurableAtFilter (fun v => (ι v)⁻¹) (𝓝 u) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hgIoo u ⟨hpos, huE⟩
      have hcont : ContinuousAt (fun v => (ι v)⁻¹) u :=
        (hgIoo u ⟨hpos, huE⟩).continuousAt (Ioo_mem_nhds hpos huE)
      have hAt : HasStrictDerivAt (fun w => ∫ v in 0..w, (ι v)⁻¹) ((ι u)⁻¹) u :=
        intervalIntegral.integral_hasStrictDerivAt_right hInt hmeas hcont
      exact hAt.hasDerivAt.hasDerivWithinAt
  -- time is the inverse of τ.
  have htimeτ : ∀ t ∈ Ici (0 : ℝ), time (τ t) = t := by
    have hmaps : Set.MapsTo τ (Ici 0) (Ici 0) := by
      intro t ht
      have h0 := hτmono.monotoneOn (mem_Ici.mpr le_rfl) ht (mem_Ici.mp ht)
      rw [hτ0] at h0
      exact mem_Ici.mpr h0
    have hF : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => time (τ s) - s) 0 (Ici 0) x := by
      intro x hx
      have hτx : τ x ∈ Ico (0 : ℝ) τEnd := by
        have h0 := hτmono.monotoneOn (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
        rw [hτ0] at h0
        exact ⟨h0, hτlt x hx⟩
      have hchain : HasDerivWithinAt (time ∘ τ) ((ι (τ x))⁻¹ * I x) (Ici 0) x :=
        (htimederiv (τ x) hτx).comp x (hτderiv x hx) hmaps
      have hid : HasDerivWithinAt (fun s => s) 1 (Ici 0) x := hasDerivWithinAt_id x (Ici 0)
      have h := hchain.sub hid
      convert h using 1 <;> try rfl
      rw [← hIform x hx, inv_mul_cancel₀ (ne_of_gt (hIpos x hx)), sub_self]
    intro t ht
    have h := eq_of_zero_derivWithin_Ici hF ht
    have h2 : time (τ t) - t = time (τ 0) - 0 := h
    rw [hτ0, htime0, sub_zero] at h2
    linarith
  have hInv : ∀ u ∈ Ico (0 : ℝ) τEnd, ∃ t ∈ Ici (0 : ℝ), τ t = u ∧ time u = t := by
    intro u hu
    have hmem : u ∈ τ '' Ici 0 := by rw [hτrange]; exact hu
    obtain ⟨t, ht, hteq⟩ := hmem
    exact ⟨t, ht, hteq, by rw [← hteq, htimeτ t ht]⟩
  have hτtime : ∀ u ∈ Ico (0 : ℝ) τEnd, τ (time u) = u := by
    intro u hu
    obtain ⟨t, ht, hteq, htime⟩ := hInv u hu
    rw [htime, hteq]
  have hStime : ∀ u ∈ Ico (0 : ℝ) τEnd, S (time u) = σ u := by
    intro u hu
    obtain ⟨t, ht, hteq, htime⟩ := hInv u hu
    rw [htime, hSform t ht, hteq]
  have hItime : ∀ u ∈ Ico (0 : ℝ) τEnd, I (time u) = ι u := by
    intro u hu
    obtain ⟨t, ht, hteq, htime⟩ := hInv u hu
    rw [htime, hIform t ht, hteq]
  have hRtime : ∀ u ∈ Ico (0 : ℝ) τEnd, R (time u) = ρ u := by
    intro u hu
    obtain ⟨t, ht, hteq, htime⟩ := hInv u hu
    rw [htime, hRform' t ht, hteq]
  have hιint : ∀ u ∈ Ico (0 : ℝ) τEnd, IntervalIntegrable (fun v => (ι v)⁻¹) volume 0 u := by
    intro u hu
    obtain ⟨hu0, huE⟩ := mem_Ico.mp hu
    apply ContinuousOn.intervalIntegrable_of_Icc hu0
    apply hgcont.mono
    intro x hx
    exact ⟨hx.1, lt_of_le_of_lt hx.2 huE⟩
  have htime_nonneg : ∀ u ∈ Ico (0 : ℝ) τEnd, 0 ≤ time u := by
    intro u hu
    obtain ⟨hu0, huE⟩ := mem_Ico.mp hu
    have h : (0 : ℝ) ≤ ∫ v in 0..u, (ι v)⁻¹ :=
      intervalIntegral.integral_nonneg hu0
        (fun v hv => le_of_lt (inv_pos.mpr (hιpos v ⟨hv.1, lt_of_le_of_lt hv.2 huE⟩)))
    exact h
  have hScomp : ∀ u ∈ Ico (0 : ℝ) τEnd,
      HasDerivWithinAt (S ∘ time) (-β * σ u) (Ico 0 τEnd) u := by
    intro u hu
    have hσw : HasDerivWithinAt (fun w => S 0 * Real.exp (-β * w)) (-β * σ u) (Ico 0 τEnd) u :=
      (hσderiv u).hasDerivWithinAt
    have heq : (S ∘ time) =ᶠ[𝓝[Ico 0 τEnd] u] (fun w => S 0 * Real.exp (-β * w)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      change S (time y) = S 0 * Real.exp (-β * y)
      rw [hStime y hy]
    have hpt : (S ∘ time) u = (fun w => S 0 * Real.exp (-β * w)) u := by
      change S (time u) = _
      rw [hStime u hu]
    exact hσw.congr_of_eventuallyEq heq hpt
  have hIcomp : ∀ u ∈ Ico (0 : ℝ) τEnd,
      HasDerivWithinAt (I ∘ time) (β * σ u - γ) (Ico 0 τEnd) u := by
    intro u hu
    have hιw : HasDerivWithinAt (fun w => I 0 + S 0 * (1 - Real.exp (-β * w)) - γ * w)
        (β * σ u - γ) (Ico 0 τEnd) u := (hιderiv u).hasDerivWithinAt
    have heq : (I ∘ time) =ᶠ[𝓝[Ico 0 τEnd] u]
        (fun w => I 0 + S 0 * (1 - Real.exp (-β * w)) - γ * w) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      change I (time y) = I 0 + S 0 * (1 - Real.exp (-β * y)) - γ * y
      rw [hItime y hy]
    have hpt : (I ∘ time) u = (fun w => I 0 + S 0 * (1 - Real.exp (-β * w)) - γ * w) u := by
      change I (time u) = _
      rw [hItime u hu]
    exact hιw.congr_of_eventuallyEq heq hpt
  have hRcomp : ∀ u ∈ Ico (0 : ℝ) τEnd,
      HasDerivWithinAt (R ∘ time) γ (Ico 0 τEnd) u := by
    intro u hu
    have hρw : HasDerivWithinAt (fun w => R 0 + γ * w) γ (Ico 0 τEnd) u :=
      (hρderiv u).hasDerivWithinAt
    have heq : (R ∘ time) =ᶠ[𝓝[Ico 0 τEnd] u] (fun w => R 0 + γ * w) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      change R (time y) = R 0 + γ * y
      rw [hRtime y hy]
    have hpt : (R ∘ time) u = (fun w => R 0 + γ * w) u := by
      change R (time u) = _
      rw [hRtime u hu]
    exact hρw.congr_of_eventuallyEq heq hpt
  -- Basic facts about R₀ and τp.
  have hR₀S0 : 1 < R₀ * S 0 := by
    have hR₀e : R₀ = β / γ := rfl
    rw [hR₀e]
    have hR₀pos : 0 < β / γ := div_pos hβ hγ
    have h := mul_lt_mul_of_pos_left hgrow hR₀pos
    rwa [mul_inv_cancel₀ (ne_of_gt hR₀pos)] at h
  have hRS0pos : 0 < R₀ * S 0 := zero_lt_one.trans hR₀S0
  have hτp_eq : τp = Real.log (R₀ * S 0) / β := rfl
  have hτp_nonneg : 0 ≤ τp := by
    rw [hτp_eq]
    exact div_nonneg (Real.log_nonneg (le_of_lt hR₀S0)) (le_of_lt hβ)
  have hτp_pos : 0 < τp := by
    rw [hτp_eq]
    exact div_pos (Real.log_pos hR₀S0) hβ
  have hσanti : ∀ a b : ℝ, a < b → σ b < σ a := by
    intro a b hab
    have h1 : -β * b < -β * a := by
      have h2 : β * a < β * b := mul_lt_mul_of_pos_left hab hβ
      linarith
    have h3 : Real.exp (-β * b) < Real.exp (-β * a) := Real.exp_lt_exp.mpr h1
    have h4 : S 0 * Real.exp (-β * b) < S 0 * Real.exp (-β * a) :=
      mul_lt_mul_of_pos_left h3 hS₀
    exact h4
  have hστp : σ τp = R₀⁻¹ := by
    have hlog : -β * (Real.log (R₀ * S 0) / β) = -Real.log (R₀ * S 0) := by
      field_simp
    have hσe : σ τp = S 0 * Real.exp (-β * τp) := rfl
    rw [hσe, hτp_eq, hlog, Real.exp_neg, Real.exp_log hRS0pos,
      mul_inv, ← mul_assoc, mul_comm (S 0) (R₀⁻¹), mul_assoc,
      mul_inv_cancel₀ hS₀ne, mul_one]
  have hβR₀ : β * R₀⁻¹ = γ := by
    have hR₀e : R₀ = β / γ := rfl
    rw [hR₀e, inv_div, mul_comm β (γ / β), div_mul_cancel₀ _ hβne]
  -- τp lies in the range: otherwise S stays above threshold and τ is unbounded.
  have hτp_lt : τp < τEnd := by
    by_contra hle
    have hle' : τEnd ≤ τp := le_of_not_gt hle
    have habove : ∀ t ∈ Ici (0 : ℝ), R₀⁻¹ < S t := by
      intro t ht
      have hτt : τ t < τp := lt_of_lt_of_le (hτlt t ht) hle'
      rw [hSform t ht, ← hστp]
      exact hσanti _ _ hτt
    have hImono : MonotoneOn I (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hIcont
        (f' := fun x => β * S x * I x / 1 - γ * I x) ?_ ?_
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : (0 : ℝ) < x := hx
        exact ((hsol.hasDerivAt_infected x (mem_Ici.mpr (le_of_lt hx0))).hasDerivWithinAt :
          HasDerivWithinAt I _ (interior (Ici 0)) x)
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : (0 : ℝ) < x := hx
        have hxmem : x ∈ Ici (0 : ℝ) := mem_Ici.mpr (le_of_lt hx0)
        have hSx : R₀⁻¹ < S x := habove x hxmem
        have h1 : (1 : ℝ) < R₀ * S x := by
          have h := mul_lt_mul_of_pos_left hSx hR₀
          rwa [mul_inv_cancel₀ (ne_of_gt hR₀)] at h
        have hβS : γ < β * S x := by
          have hR₀e : R₀ = β / γ := rfl
          rw [hR₀e, div_mul_eq_mul_div, lt_div_iff₀ hγ, one_mul] at h1
          exact h1
        have e : β * S x * I x / 1 - γ * I x = I x * (β * S x - γ) := by ring
        rw [e]
        exact mul_nonneg (le_of_lt (hIpos x hxmem)) (le_of_lt (sub_pos.mpr hβS))
    have hlinear : ∀ t ∈ Ici (0 : ℝ), I 0 * t ≤ τ t := by
      intro t ht
      have ht0 : (0 : ℝ) ≤ t := ht
      have hmono : (∫ _ in 0..t, I 0) ≤ ∫ x in 0..t, I x :=
        intervalIntegral.integral_mono_on ht0 (continuous_const.intervalIntegrable 0 t)
          (hIint 0 t le_rfl ht0)
          (fun x hx => hImono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.1) hx.1)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hτt : (∫ x in 0..t, I x) = τ t := rfl
      rw [hτt] at hmono
      rwa [mul_comm (I 0) t]
    have hub : ∀ t ∈ Ici (0 : ℝ), I 0 * t ≤ (S 0 + I 0) / γ := fun t ht =>
      (hlinear t ht).trans (le_of_lt (hτbound t ht))
    have hlim : Tendsto (fun t => I 0 * t) atTop atTop :=
      Tendsto.const_mul_atTop hI₀ tendsto_id
    have hev : ∀ᶠ t in atTop, (S 0 + I 0) / γ < I 0 * t :=
      hlim.eventually (eventually_gt_atTop _)
    obtain ⟨t, hgt, htge⟩ := (hev.and (eventually_ge_atTop 0)).exists
    exact absurd (hub t (mem_Ici.mpr htge)) (not_le.mpr hgt)
  have hτpmem : τp ∈ Ico (0 : ℝ) τEnd := ⟨hτp_nonneg, hτp_lt⟩
  obtain ⟨tp, htpmem, hτtp⟩ : ∃ tp ∈ Ici (0 : ℝ), τ tp = τp := by
    have hmem : τp ∈ τ '' Ici 0 := by rw [hτrange]; exact hτpmem
    obtain ⟨t, ht, hteq⟩ := hmem
    exact ⟨t, ht, hteq⟩
  have htp_pos : 0 < tp := by
    have hne : tp ≠ 0 := by
      intro hcon
      rw [hcon, hτ0] at hτtp
      linarith [hτp_pos]
    exact lt_of_le_of_ne' (mem_Ici.mp htpmem) hne
  have hStp : S tp = R₀⁻¹ := by
    rw [hSform tp htpmem, hτtp, hστp]
  have htp_time : tp = time τp := by
    rw [← hτtp, htimeτ tp htpmem]
  have hexpτp : Real.exp (-β * τp) = (R₀ * S 0)⁻¹ := by
    rw [hτp_eq]
    have hlog : -β * (Real.log (R₀ * S 0) / β) = -Real.log (R₀ * S 0) := by
      field_simp
    rw [hlog, Real.exp_neg, Real.exp_log hRS0pos]
  have hγτp : γ * τp = R₀⁻¹ * Real.log (R₀ * S 0) := by
    have hR₀e : R₀ = β / γ := rfl
    rw [hτp_eq, hR₀e, inv_div]
    ring
  have hItp : I tp = I 0 + S 0 - R₀⁻¹ * (1 + Real.log (R₀ * S 0)) := by
    have h1 : I tp = ι τp := by rw [hIform tp htpmem, hτtp]
    have h2 : ι τp = I 0 + S 0 * (1 - Real.exp (-β * τp)) - γ * τp := rfl
    rw [h1, h2, hexpτp, hγτp]
    have hS0inv : S 0 * (1 - (R₀ * S 0)⁻¹) = S 0 - R₀⁻¹ := by
      have hS0R0 : S 0 * (R₀ * S 0)⁻¹ = R₀⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_comm (S 0) (R₀⁻¹), mul_assoc,
          mul_inv_cancel₀ hS₀ne, mul_one]
      rw [mul_sub, mul_one, hS0R0]
    rw [hS0inv]
    ring
  -- Unimodality of ι: strict increase then strict decrease.
  have hιmono : StrictMonoOn (fun u => I 0 + S 0 * (1 - Real.exp (-β * u)) - γ * u)
      (Icc 0 τp) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 τp) hιcont.continuousOn
      (f' := fun x => β * (S 0 * Real.exp (-β * x)) - γ) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hιderiv x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxτp : x < τp := (mem_Ioo.mp hx).2
      have hσx : σ τp < σ x := hσanti x τp hxτp
      rw [hστp] at hσx
      have hσe : σ x = S 0 * Real.exp (-β * x) := rfl
      rw [hσe] at hσx
      have h := mul_lt_mul_of_pos_left hσx hβ
      rw [hβR₀] at h
      linarith
  have hιanti : StrictAntiOn (fun u => I 0 + S 0 * (1 - Real.exp (-β * u)) - γ * u)
      (Icc τp τEnd) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc τp τEnd) hιcont.continuousOn
      (f' := fun x => β * (S 0 * Real.exp (-β * x)) - γ) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hιderiv x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxτp : τp < x := (mem_Ioo.mp hx).1
      have hσx : σ x < σ τp := hσanti τp x hxτp
      rw [hστp] at hσx
      have hσe : σ x = S 0 * Real.exp (-β * x) := rfl
      rw [hσe] at hσx
      have h := mul_lt_mul_of_pos_left hσx hβ
      rw [hβR₀] at h
      linarith
  have hιle : ∀ u ∈ Ico (0 : ℝ) τEnd, ι u ≤ ι τp := by
    intro u hu
    obtain ⟨hu0, huE⟩ := mem_Ico.mp hu
    rcases le_total u τp with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have h1 : u ∈ Icc (0 : ℝ) τp := ⟨hu0, le_of_lt hlt⟩
        have h2 : τp ∈ Icc (0 : ℝ) τp := ⟨hτp_nonneg, le_rfl⟩
        exact le_of_lt (hιmono h1 h2 hlt)
    · rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · have h1 : τp ∈ Icc τp τEnd := ⟨le_rfl, le_of_lt hτp_lt⟩
        have h2 : u ∈ Icc τp τEnd := ⟨le_of_lt hlt, le_of_lt huE⟩
        exact le_of_lt (hιanti h1 h2 hlt)
  have hιeq : ∀ u ∈ Ico (0 : ℝ) τEnd, ι u = ι τp → u = τp := by
    intro u hu heq
    obtain ⟨hu0, huE⟩ := mem_Ico.mp hu
    rcases lt_trichotomy u τp with hlt | heq' | hgt
    · have h1 : u ∈ Icc (0 : ℝ) τp := ⟨hu0, le_of_lt hlt⟩
      have h2 : τp ∈ Icc (0 : ℝ) τp := ⟨hτp_nonneg, le_rfl⟩
      have h : ι u < ι τp := hιmono h1 h2 hlt
      rw [heq] at h
      exact absurd h (lt_irrefl _)
    · exact heq'
    · have h1 : τp ∈ Icc τp τEnd := ⟨le_rfl, le_of_lt hτp_lt⟩
      have h2 : u ∈ Icc τp τEnd := ⟨le_of_lt hgt, le_of_lt huE⟩
      have h : ι u < ι τp := hιanti h1 h2 hgt
      rw [heq] at h
      exact absurd h (lt_irrefl _)
  have htpmax : IsMaxOn I (Ici 0) tp := by
    rw [isMaxOn_iff]
    intro s hs
    have h1 : I s = ι (τ s) := hIform s hs
    have h2 : I tp = ι τp := by rw [hIform tp htpmem, hτtp]
    rw [h1, h2]
    have hmem : τ s ∈ Ico (0 : ℝ) τEnd := by
      have h0 := hτmono.monotoneOn (mem_Ici.mpr le_rfl) hs (mem_Ici.mp hs)
      rw [hτ0] at h0
      exact ⟨h0, hτlt s hs⟩
    exact hιle _ hmem
  have hmaxiff : ∀ t ∈ Ici (0 : ℝ), IsMaxOn I (Ici 0) t ↔ S t = R₀⁻¹ := by
    intro t ht
    constructor
    · intro hmax
      have h1 : I tp ≤ I t := (isMaxOn_iff.mp hmax) tp htpmem
      have h2 : I t ≤ I tp := (isMaxOn_iff.mp htpmax) t ht
      have heq : I t = I tp := le_antisymm h2 h1
      have h3 : ι (τ t) = ι τp := by
        have e1 : ι (τ t) = I t := (hIform t ht).symm
        have e2 : ι τp = I tp := by
          rw [← hτtp]
          exact (hIform tp htpmem).symm
        rw [e1, e2, heq]
      have hmem : τ t ∈ Ico (0 : ℝ) τEnd := by
        have h0 := hτmono.monotoneOn (mem_Ici.mpr le_rfl) ht (mem_Ici.mp ht)
        rw [hτ0] at h0
        exact ⟨h0, hτlt t ht⟩
      have hτt : τ t = τp := hιeq (τ t) hmem h3
      rw [hSform t ht, hτt, hστp]
    · intro hSt
      have hσinj : Function.Injective σ := by
        have hanti : StrictAnti σ := fun a b hab => hσanti a b hab
        exact hanti.injective
      have hτt : τ t = τp := by
        apply hσinj
        rw [← hSform t ht, hστp]
        exact hSt
      have hIt : I t = I tp := by
        rw [hIform t ht, hIform tp htpmem, hτt, hτtp]
      rw [isMaxOn_iff]
      intro s hs
      rw [hIt]
      exact (isMaxOn_iff.mp htpmax) s hs
  -- Small-seed limit of the peak-height formula.
  have hlim : ∀ s₀ i₀ : ℕ → ℝ,
      (∀ n, 0 < s₀ n ∧ 0 < i₀ n ∧ R₀⁻¹ < s₀ n) →
      Tendsto s₀ atTop (𝓝 1) → Tendsto i₀ atTop (𝓝 0) →
      Tendsto (fun n => i₀ n + s₀ n - R₀⁻¹ * (1 + Real.log (R₀ * s₀ n)))
        atTop (𝓝 (1 - R₀⁻¹ * (1 + Real.log R₀))) := by
    intro s₀ i₀ _ hs₀ hi₀
    have hR₀ne : R₀ ≠ 0 := ne_of_gt hR₀
    have hlog : Tendsto (fun n => Real.log (R₀ * s₀ n)) atTop (𝓝 (Real.log R₀)) := by
      have h1 : Tendsto (fun n => R₀ * s₀ n) atTop (𝓝 (R₀ * 1)) :=
        tendsto_const_nhds.mul hs₀
      rw [mul_one] at h1
      exact (Real.continuousAt_log hR₀ne).tendsto.comp h1
    have h3 : Tendsto (fun n => R₀⁻¹ * (1 + Real.log (R₀ * s₀ n))) atTop
        (𝓝 (R₀⁻¹ * (1 + Real.log R₀))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hlog)
    have h4 := (hi₀.add hs₀).sub h3
    have h5 : (0 : ℝ) + 1 = 1 := zero_add 1
    rw [h5] at h4
    exact h4
  refine ⟨hInt, hτEnd_pos, hτlim, hτ0, hτderiv, hτmono, hτrange, ?_, ?_, ?_, hlim⟩
  · intro t ht
    exact ⟨hSpos t ht, hIpos t ht, hSform t ht, hIform t ht, hRform' t ht, htimeτ t ht⟩
  · intro u hu
    exact ⟨hιpos u hu, hιint u hu, htime_nonneg u hu, hτtime u hu,
      hStime u hu, hItime u hu, hRtime u hu, hScomp u hu, hIcomp u hu, hRcomp u hu⟩
  · exact ⟨tp, htp_pos, htpmax, hStp, hItp, hτpmem, hτtp, htp_time, hmaxiff⟩

end Domains.Biology.Epidemiology.SIRPeak
