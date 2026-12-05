/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.DiffusionLimitedRate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Steady radial current with an interaction potential

For positive `D`, `kT` and contact radius `R`, a potential `U` differentiable on `[R, ∞)` with
`U(r) → 0` at infinity, and `r ↦ e^{U(r)/kT} r^{-2}` integrable on `(R, ∞)`, `current_eq` shows
that a steady radial profile with `n(R) = 0` and `n(r) → n₀` exists for every real `n₀`, and that
every such profile carries current `J = 4π D n₀ / invBeta`, where `invBeta` is
`1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr`. This is the steady current of Debye's Appendix (1942);
dividing by `n₀ > 0` gives the rate constant `k_D = 4π D β` of his equation (5), before the
Stokes–Einstein diffusion coefficient is substituted.

## References

Sources: P. Debye, "Reaction rates in ionic solutions", Transactions of the Electrochemical
Society 82 (1942) 265–272, equations (4′), (5) and Appendix; M. v. Smoluchowski, "Versuch einer
mathematischen Theorie der Koagulationskinetik kolloider Lösungen", Zeitschrift für physikalische
Chemie 92 (1917) 129–168.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted

open MeasureTheory Filter Topology Set

/-- `1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr`. -/
noncomputable def invBeta (kT R : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi R, Real.exp (U r / kT) / r ^ 2

/-- `e^{U(r)/kT} → 1` as `r → ∞` when `U → 0`. -/
private theorem tendsto_weight (U : ℝ → ℝ) (kT : ℝ)
    (hU0 : Tendsto U atTop (𝓝 0)) :
    Tendsto (fun r => Real.exp (U r / kT)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r => U r / kT) atTop (𝓝 0) := by
    simpa only [zero_div] using hU0.div_const kT
  have h2 : Tendsto (fun r => Real.exp (U r / kT)) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp h1
  simpa only [Real.exp_zero] using h2

/-- `e^{U/kT}` is continuous on `[R, ∞)` when `U` is differentiable there. -/
private theorem continuousOn_weight (U : ℝ → ℝ) (kT R : ℝ)
    (U' : ℝ → ℝ) (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r) :
    ContinuousOn (fun r => Real.exp (U r / kT)) (Ici R) := by
  have hUcont : ContinuousOn U (Ici R) := fun x hx => (hU x hx).continuousWithinAt
  have hdiv : ContinuousOn (fun r => U r / kT) (Ici R) := hUcont.div_const kT
  exact Real.continuous_exp.comp_continuousOn hdiv

/-- `e^{U/kT} / r^2` is continuous on `[R, ∞)`. -/
private theorem continuousOn_integrand (U : ℝ → ℝ) (kT R : ℝ)
    (U' : ℝ → ℝ) (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r)
    (hR : 0 < R) :
    ContinuousOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ici R) := by
  have hw := continuousOn_weight U kT R U' hU
  have hsq : ContinuousOn (fun r : ℝ => r ^ 2) (Ici R) := (continuous_pow 2).continuousOn
  refine hw.div hsq fun x hx => pow_ne_zero 2 ?_
  exact (hR.trans_le hx).ne'

/-- Derivative of `e^{U/kT}` within `[R, ∞)`. -/
private theorem hasDerivWithinAt_weight (U U' : ℝ → ℝ) (kT R : ℝ)
    (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r) (r : ℝ) (hr : R ≤ r) :
    HasDerivWithinAt (fun r => Real.exp (U r / kT))
      (Real.exp (U r / kT) * (U' r / kT)) (Ici R) r :=
  ((hU r hr).div_const kT).exp

/-- `invBeta` is strictly positive. -/
private theorem invBeta_pos (U : ℝ → ℝ) (kT R : ℝ) (hR : 0 < R)
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) :
    0 < invBeta kT R U := by
  have hnonneg :
      0 ≤ᵐ[volume.restrict (Ioi R)] (fun r => Real.exp (U r / kT) / r ^ 2) :=
    Filter.Eventually.of_forall fun r => by positivity
  have hsub : Ioi R ⊆ Function.support (fun r => Real.exp (U r / kT) / r ^ 2) := by
    intro r hr
    rw [Function.mem_support]
    exact div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 (hR.trans hr).ne')
  have hsup : 0 < volume (Function.support (fun r => Real.exp (U r / kT) / r ^ 2) ∩ Ioi R) := by
    rw [Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioi, lt_top_iff_ne_top]
    exact ENNReal.zero_ne_top
  have h := (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint).mpr hsup
  exact h

/-- The primitive `F(r) = ∫_R^r e^{U/kT} s^{-2} ds` has derivative `e^{U(r)/kT} r^{-2}`
within `[R, ∞)`. -/
private theorem hasDerivWithinAt_integralF (U U' : ℝ → ℝ) (kT R : ℝ)
    (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r) (hR : 0 < R) (r : ℝ)
    (hr : R ≤ r) :
    HasDerivWithinAt (fun u => ∫ x in R..u, Real.exp (U x / kT) / x ^ 2)
      (Real.exp (U r / kT) / r ^ 2) (Ici R) r := by
  have hcont : ContinuousOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ici R) :=
    continuousOn_integrand U kT R U' hU hR
  have hInt : IntervalIntegrable (fun r => Real.exp (U r / kT) / r ^ 2) volume R r :=
    ContinuousOn.intervalIntegrable
      (hcont.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self))
  rcases hr.eq_or_lt with rfl | hlt
  · exact intervalIntegral.integral_hasDerivWithinAt_right (s := Ici R) (t := Ioi R) hInt
      ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi R)
      ((hcont R (le_refl R)).mono Ioi_subset_Ici_self)
  · have hmeas : StronglyMeasurableAtFilter
        (fun r => Real.exp (U r / kT) / r ^ 2) (𝓝 r) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (hcont.mono Ioi_subset_Ici_self) r hlt
    have hcone : ContinuousAt (fun r => Real.exp (U r / kT) / r ^ 2) r :=
      hcont.continuousAt (mem_of_superset (Ioi_mem_nhds hlt) Ioi_subset_Ici_self)
    exact (intervalIntegral.integral_hasDerivAt_right hInt hmeas hcone).hasDerivWithinAt

/-- **Steady radial current with an interaction potential** (Debye 1942): let `D, kT, R > 0`, let
`U` have derivative `U'(r)` within `[R, ∞)` at every `r ≥ R`, let `U(r) → 0` as `r → ∞`, and let
`r ↦ e^{U(r)/kT} r^{-2}` be integrable on `(R, ∞)`. For every real asymptotic value `n₀` (without
restricting `n` to be nonnegative), there is a steady radial profile `n` with some current `J`,
`n(R) = 0` and `n(r) → n₀`, and every such profile satisfies `J = 4π D β n₀` with
`1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr` (so `J = 0` at `n₀ = 0`). When `n` is a nonnegative density
with positive bulk density `n₀ > 0`, the quotient `k_D = J / n₀ = 4π D β` is the
diffusion-limited rate constant.

Source: Debye (1942), equation (5) and Appendix. -/
public theorem current_eq (D kT R : ℝ) (hD : 0 < D) (hkT : 0 < kT) (hR : 0 < R)
    (U U' : ℝ → ℝ) (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r)
    (hU0 : Tendsto U atTop (𝓝 0))
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) (n₀ : ℝ) :
    (∃ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile D kT R U' n J ∧ n R = 0 ∧
        Tendsto n atTop (𝓝 n₀)) ∧
      ∀ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile D kT R U' n J → n R = 0 →
        Tendsto n atTop (𝓝 n₀) → J = 4 * Real.pi * D * n₀ / invBeta kT R U := by
  have hB : invBeta kT R U ≠ 0 := (invBeta_pos U kT R hR hint).ne'
  have hwlim : Tendsto (fun r => Real.exp (U r / kT)) atTop (𝓝 1) :=
    tendsto_weight U kT hU0
  constructor
  · -- existence: the profile `n₀ · F / (B · w)` with `F(r) = ∫_R^r e^{U/kT} s^{-2} ds`
    set c : ℝ := n₀ / invBeta kT R U with hc
    have hderiv : ∀ r, R ≤ r → HasDerivWithinAt
        (fun r => c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) / Real.exp (U r / kT))
        ((c * (Real.exp (U r / kT) / r ^ 2) * Real.exp (U r / kT) -
          c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) *
            (Real.exp (U r / kT) * (U' r / kT))) / (Real.exp (U r / kT)) ^ 2)
        (Ici R) r := by
      intro r hr
      have hF := hasDerivWithinAt_integralF U U' kT R hU hR r hr
      have hw := hasDerivWithinAt_weight U U' kT R hU r hr
      have hw0 : Real.exp (U r / kT) ≠ 0 := Real.exp_ne_zero _
      exact (hF.const_mul c).div hw hw0
    have hsum : ∀ r, R ≤ r →
        ((c * (Real.exp (U r / kT) / r ^ 2) * Real.exp (U r / kT) -
          c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) *
            (Real.exp (U r / kT) * (U' r / kT))) / (Real.exp (U r / kT)) ^ 2) +
          ((c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2)) / Real.exp (U r / kT)) *
            U' r / kT = c / r ^ 2 := by
      intro r hr
      have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      have hw0 : Real.exp (U r / kT) ≠ 0 := Real.exp_ne_zero _
      field_simp
      ring
    have hcurr : ∀ r, R ≤ r → 4 * Real.pi * r ^ 2 * D *
        (((c * (Real.exp (U r / kT) / r ^ 2) * Real.exp (U r / kT) -
          c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) *
            (Real.exp (U r / kT) * (U' r / kT))) / (Real.exp (U r / kT)) ^ 2) +
          ((c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2)) / Real.exp (U r / kT)) *
            U' r / kT) = 4 * Real.pi * D * c := by
      intro r hr
      rw [hsum r hr]
      have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      field_simp
    have hnR0 : (fun r => c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) /
        Real.exp (U r / kT)) R = 0 := by
      simp only [intervalIntegral.integral_same, mul_zero, zero_div]
    have hFlim : Tendsto (fun u => ∫ x in R..u, Real.exp (U x / kT) / x ^ 2) atTop
        (𝓝 (invBeta kT R U)) :=
      intervalIntegral_tendsto_integral_Ioi R hint tendsto_id
    have hnlim : Tendsto
        (fun r => c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) / Real.exp (U r / kT))
        atTop (𝓝 n₀) := by
      have hval : c * invBeta kT R U / 1 = n₀ := by
        rw [hc, div_one]
        exact div_mul_cancel₀ _ hB
      have hdiv : Tendsto
          (fun r => c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) / Real.exp (U r / kT))
          atTop (𝓝 (c * invBeta kT R U / 1)) :=
        (hFlim.const_mul c).div hwlim one_ne_zero
      simpa only [hval] using hdiv
    refine ⟨fun r => c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) / Real.exp (U r / kT),
      4 * Real.pi * D * c,
      ⟨fun r => (c * (Real.exp (U r / kT) / r ^ 2) * Real.exp (U r / kT) -
          c * (∫ x in R..r, Real.exp (U x / kT) / x ^ 2) *
            (Real.exp (U r / kT) * (U' r / kT))) / (Real.exp (U r / kT)) ^ 2,
        fun r hr => ⟨hderiv r hr, hcurr r hr⟩⟩, hnR0, hnlim⟩
  · -- uniqueness: `m = n · w` has constant-multiple derivative; FTC on `(R, ∞)` gives the law
    intro n J hn hnR hlim
    obtain ⟨n', hn'⟩ := hn
    have hderiv : ∀ r, R ≤ r → HasDerivWithinAt (fun r => n r * Real.exp (U r / kT))
        ((J / (4 * Real.pi * D)) * (Real.exp (U r / kT) / r ^ 2)) (Ici R) r := by
      intro r hr
      obtain ⟨hdn, hcur⟩ := hn' r hr
      have hdw := hasDerivWithinAt_weight U U' kT R hU r hr
      have hmul := hdn.mul hdw
      have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      have hK : (4 * Real.pi * r ^ 2 * D) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (pow_ne_zero 2 hr0))
          hD.ne'
      have hS : n' r + n r * U' r / kT = J / (4 * Real.pi * r ^ 2 * D) := by
        rw [eq_div_iff hK]
        linear_combination hcur
      have hval : n' r * Real.exp (U r / kT) + n r * (Real.exp (U r / kT) * (U' r / kT)) =
          (J / (4 * Real.pi * D)) * (Real.exp (U r / kT) / r ^ 2) := by
        have hexpand : n' r * Real.exp (U r / kT) + n r * (Real.exp (U r / kT) * (U' r / kT)) =
            Real.exp (U r / kT) * (n' r + n r * U' r / kT) := by ring
        rw [hexpand, hS]
        have h4D : (4 * Real.pi * D) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hD.ne'
        field_simp
      have hmul' : HasDerivWithinAt (fun r => n r * Real.exp (U r / kT))
          (n' r * Real.exp (U r / kT) + n r * (Real.exp (U r / kT) * (U' r / kT)))
          (Ici R) r := hmul
      rw [hval] at hmul'
      exact hmul'
    have hderivAt : ∀ x ∈ Ioi R, HasDerivAt (fun r => n r * Real.exp (U r / kT))
        ((J / (4 * Real.pi * D)) * (Real.exp (U x / kT) / x ^ 2)) x := by
      intro x hx
      exact (hderiv x hx.le).hasDerivAt (mem_of_superset (Ioi_mem_nhds hx) Ioi_subset_Ici_self)
    have hcont : ContinuousWithinAt (fun r => n r * Real.exp (U r / kT)) (Ici R) R :=
      (hderiv R le_rfl).continuousWithinAt
    have hint' : IntegrableOn
        (fun r => (J / (4 * Real.pi * D)) * (Real.exp (U r / kT) / r ^ 2)) (Ioi R) :=
      Integrable.const_mul hint _
    have hlim' : Tendsto (fun r => n r * Real.exp (U r / kT)) atTop (𝓝 n₀) := by
      simpa only [mul_one] using hlim.mul hwlim
    have hFTC : ∫ x in Ioi R, (J / (4 * Real.pi * D)) * (Real.exp (U x / kT) / x ^ 2) =
        n₀ - (fun r => n r * Real.exp (U r / kT)) R :=
      integral_Ioi_of_hasDerivAt_of_tendsto hcont hderivAt hint' hlim'
    have hmR : (fun r => n r * Real.exp (U r / kT)) R = 0 := by
      simp only [hnR, zero_mul]
    have hLHS : ∫ x in Ioi R, (J / (4 * Real.pi * D)) * (Real.exp (U x / kT) / x ^ 2) =
        (J / (4 * Real.pi * D)) * (∫ x in Ioi R, Real.exp (U x / kT) / x ^ 2) :=
      integral_const_mul _ _
    have hmain : (J / (4 * Real.pi * D)) * (∫ x in Ioi R, Real.exp (U x / kT) / x ^ 2) = n₀ := by
      rw [← hLHS, hFTC, hmR, sub_zero]
    have hmain' : (J / (4 * Real.pi * D)) * invBeta kT R U = n₀ := hmain
    have h4D : (4 * Real.pi * D) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hD.ne'
    rw [eq_div_iff hB]
    field_simp [h4D] at hmain'
    linear_combination hmain'

end WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted
