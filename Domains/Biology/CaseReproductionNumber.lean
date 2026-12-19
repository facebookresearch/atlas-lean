/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Case and instantaneous reproduction numbers

Case reproduction is the forward average of instantaneous reproduction under
separable infectiousness and a normalized generation-time distribution.

This module defines the instantaneous and case reproduction numbers
(`instantaneousReproduction`, `caseReproduction`), total infectivity
(`totalInfectivity`), the generation-interval measure
(`generationIntervalMeasure`) and their binned counterparts
(`binnedInstantaneousReproduction`, `binnedCaseReproduction`,
`binnedTotalInfectivity`), and proves `caseReproduction_eq_forwardAverage`.

Sources: C. Fraser, *Estimating individual and household reproduction numbers in
an emerging epidemic*, PLoS ONE (2007), Methods, equations (1)–(12) and (22)–(39),
https://doi.org/10.1371/journal.pone.0000758; J. Wallinga and M. Lipsitch,
*How generation intervals shape the relationship between growth rates and
reproductive numbers*, Proceedings of the Royal Society B (2007), equation (2.9),
https://doi.org/10.1098/rspb.2006.3754.
-/

@[expose] public section

open MeasureTheory Set

namespace WantedExt.Biology.Epidemiology

/-- The instantaneous reproduction number at calendar time `t`, `R(t) = ∫_0^∞ β(t, τ) dτ`: the
infectiousness `β t τ` integrated over infection ages `τ ≥ 0`, taken as `0` when the integral does
not converge. Fraser (2007), equation (3), defines it for the nonnegative infectiousness of the
renewal model (1) as the average number of people someone infected at time `t` could expect to
infect should conditions remain unchanged. -/
noncomputable def instantaneousReproduction (β : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), β t τ

/-- The case reproduction number of an individual infected at calendar time `t`,
`R_c(t) = ∫_0^∞ β(t + τ, τ) dτ`, taken as `0` when the integral does not converge. Fraser (2007),
equation (2), defines it for the nonnegative infectiousness of the renewal model (1) as the average
number of people someone infected at time `t` can expect to infect, the total infection hazard from
time `t` onwards. -/
noncomputable def caseReproduction (β : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), β (t + τ) τ

/-- The total infectivity at calendar time `t`, `∫_0^∞ I(t - τ) w(τ) dτ`: past incidence weighted by
`w`, taken as `0` when the integral does not converge. It is the denominator of the estimator (7) of
the instantaneous reproduction number in Fraser (2007), where `I` is the mean incidence and `w` the
generation time distribution, of total integral 1 (equations (5) and (6)). -/
noncomputable def totalInfectivity (I w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), I (t - τ) * w τ

/-- The measure on `[0, ∞)` with density `w`, negative values of `w` counting as `0`. Wallinga and
Lipsitch (2007, section 2(b)) take the generation-interval distribution `g(a)`, `a ≥ 0`, to be a
probability density. -/
noncomputable def generationIntervalMeasure (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).withDensity (fun τ => ENNReal.ofReal (w τ))

/-- The instantaneous reproduction number for incidence reported in bins, `∑_{j ≥ 1} β(t, j)`: the
infectiousness summed over positive integer lags, taken as `0` when the sum does not converge. In
the binned setting of Fraser (2007), incidence is a time series of cases per bin and the generation
time distribution is discretised into masses `w_j` of total 1; equations (9) and (10) are the
resulting estimators of the two reproduction numbers. -/
noncomputable def binnedInstantaneousReproduction (β : ℤ → ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, β t (j + 1)

/-- The case reproduction number for incidence reported in bins, `∑_{j ≥ 1} β(t + j, j)`: the
infectiousness of an individual infected in bin `t`, summed over positive integer lags and taken as
`0` when the sum does not converge. Fraser (2007), equations (9) and (10), gives the binned
estimators of the two reproduction numbers, with a discretised generation time distribution `w_j` of
total 1. -/
noncomputable def binnedCaseReproduction (β : ℤ → ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, β (t + (j + 1 : ℕ)) (j + 1)

/-- Past binned incidence weighted by the generation-time mass at each positive lag,
`∑_{j ≥ 1} I(t - j) w(j)`, taken as `0` when the sum does not converge. It is the denominator of the
binned estimators in Fraser (2007), equations (9) and (10), where the masses `w_j` of the
discretised generation time distribution sum to 1. -/
noncomputable def binnedTotalInfectivity (I : ℤ → ℝ) (w : ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, I (t - (j + 1 : ℕ)) * w (j + 1)

/-- **Case reproduction as a smoothed instantaneous reproduction number.**
In the renewal model without susceptible depletion, suppose the nonnegative
infectiousness kernel is separable as `β t τ = Φ t * w τ`, where `w` is a
nonnegative, integrable density of total mass one on `[0, ∞)`. Then infectiousness
is instantaneous reproduction times `w`; instantaneous reproduction is incidence
divided by total infectivity whenever the latter is positive; and case reproduction
is the forward moving average of instantaneous reproduction weighted by `w`.
For positive exponential incidence with a finite exponential moment, both numbers
are constant and equal to the reciprocal of that moment, equivalently the
Euler–Lotka `reproductionNumber` of the measure with density `w`.

The binned refinement assumes its own separable renewal kernel and a normalized mass function on
positive integer lags. It gives the incidence quotient when its denominator is positive, the forward
weighted sum, and the sum of weighted incidence quotients when all the future denominators involved
are positive. Calendar time is integer-valued, so subtraction does not truncate at zero.
Integrability of weighted past incidence and forward infectiousness, and their discrete summability
counterparts, explicitly express the finiteness needed for these reproduction numbers and averages.

Sources: C. Fraser, *Estimating individual and household reproduction numbers in
an emerging epidemic*, PLoS ONE (2007), Methods, equations (1)–(12) and (22)–(39),
https://doi.org/10.1371/journal.pone.0000758; J. Wallinga and M. Lipsitch,
*How generation intervals shape the relationship between growth rates and
reproductive numbers*, Proceedings of the Royal Society B (2007), equation (2.9),
https://doi.org/10.1098/rspb.2006.3754. -/
public theorem caseReproduction_eq_forwardAverage :
    (∀ (I Φ w : ℝ → ℝ) (β : ℝ → ℝ → ℝ)
      (hI : ∀ t, 0 ≤ I t)
      (hβ : ∀ t τ, 0 ≤ τ → 0 ≤ β t τ)
      (hw : ∀ τ, 0 ≤ τ → 0 ≤ w τ)
      (hw_integrable : IntegrableOn w (Ici (0 : ℝ)))
      (hw_mass : ∫ τ in Ici (0 : ℝ), w τ = 1)
      (hseparable : ∀ t τ, 0 ≤ τ → β t τ = Φ t * w τ)
      (hpast : ∀ t, IntegrableOn (fun τ => I (t - τ) * w τ) (Ici (0 : ℝ)))
      (hforward : ∀ t, IntegrableOn (fun τ => β (t + τ) τ) (Ici (0 : ℝ)))
      (hrenewal : ∀ t, I t = ∫ τ in Ici (0 : ℝ), β t τ * I (t - τ)),
      (∀ t τ, 0 ≤ τ → β t τ = instantaneousReproduction β t * w τ) ∧
      (∀ t, 0 < totalInfectivity I w t →
        instantaneousReproduction β t = I t / totalInfectivity I w t) ∧
      (∀ t, caseReproduction β t =
        ∫ τ in Ici (0 : ℝ), instantaneousReproduction β (t + τ) * w τ) ∧
      (∀ (r : ℝ) (hI0 : 0 < I 0)
        (hexponential : ∀ t, I t = I 0 * Real.exp (r * t))
        (hmoment : IntegrableOn (fun τ => Real.exp (-r * τ) * w τ) (Ici (0 : ℝ))),
        ∀ t,
          instantaneousReproduction β t = caseReproduction β t ∧
          caseReproduction β t =
            1 / (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) ∧
          caseReproduction β t =
            MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
              (generationIntervalMeasure w) r)) ∧
    (∀ (I Φ : ℤ → ℝ) (w : ℕ → ℝ) (β : ℤ → ℕ → ℝ)
      (hI : ∀ t, 0 ≤ I t)
      (hβ : ∀ t j, 1 ≤ j → 0 ≤ β t j)
      (hw : ∀ j, 1 ≤ j → 0 ≤ w j)
      (hw_summable : Summable (fun j : ℕ => w (j + 1)))
      (hw_mass : ∑' j : ℕ, w (j + 1) = 1)
      (hseparable : ∀ t j, 1 ≤ j → β t j = Φ t * w j)
      (hpast : ∀ t, Summable (fun j : ℕ => I (t - (j + 1 : ℕ)) * w (j + 1)))
      (hforward : ∀ t, Summable (fun j : ℕ => β (t + (j + 1 : ℕ)) (j + 1)))
      (hrenewal : ∀ t, I t = ∑' j : ℕ, β t (j + 1) * I (t - (j + 1 : ℕ))),
      (∀ t, 0 < binnedTotalInfectivity I w t →
        binnedInstantaneousReproduction β t = I t / binnedTotalInfectivity I w t) ∧
      (∀ t, binnedCaseReproduction β t =
        ∑' j : ℕ, w (j + 1) * binnedInstantaneousReproduction β (t + (j + 1 : ℕ))) ∧
      (∀ t, (∀ j : ℕ, 0 < binnedTotalInfectivity I w (t + (j + 1 : ℕ))) →
        binnedCaseReproduction β t =
          ∑' j : ℕ, w (j + 1) * I (t + (j + 1 : ℕ)) /
            binnedTotalInfectivity I w (t + (j + 1 : ℕ))))
    := by
  constructor
  · intro I Φ w β hI hβ hw hw_integrable hw_mass hseparable hpast hforward hrenewal
    have hmem : ∀ᵐ τ ∂(volume.restrict (Ici (0 : ℝ))), τ ∈ Ici (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ici
    have hR_eq : ∀ t, instantaneousReproduction β t = Φ t := by
      intro t
      have heq : (fun τ => β t τ) =ᵐ[volume.restrict (Ici (0 : ℝ))] (fun τ => Φ t * w τ) := by
        filter_upwards [hmem] with τ hτ
        exact hseparable t τ (mem_Ici.mp hτ)
      calc instantaneousReproduction β t
          = ∫ τ in Ici (0 : ℝ), Φ t * w τ := integral_congr_ae heq
        _ = Φ t * ∫ τ in Ici (0 : ℝ), w τ := integral_const_mul _ _
        _ = Φ t := by rw [hw_mass, mul_one]
    have hβR : ∀ t τ, 0 ≤ τ → β t τ = instantaneousReproduction β t * w τ := by
      intro t τ hτ
      rw [hR_eq t, hseparable t τ hτ]
    have hquot : ∀ t, 0 < totalInfectivity I w t →
        instantaneousReproduction β t = I t / totalInfectivity I w t := by
      intro t hpos
      have heq : (fun τ => β t τ * I (t - τ)) =ᵐ[volume.restrict (Ici (0 : ℝ))]
          (fun τ => instantaneousReproduction β t * (I (t - τ) * w τ)) := by
        filter_upwards [hmem] with τ hτ
        rw [hβR t τ (mem_Ici.mp hτ)]
        ring
      have hfactor : (∫ τ in Ici (0 : ℝ), β t τ * I (t - τ)) =
          instantaneousReproduction β t * totalInfectivity I w t := by
        calc (∫ τ in Ici (0 : ℝ), β t τ * I (t - τ))
            = ∫ τ in Ici (0 : ℝ), instantaneousReproduction β t * (I (t - τ) * w τ) :=
              integral_congr_ae heq
          _ = instantaneousReproduction β t * totalInfectivity I w t := by
              rw [integral_const_mul]
              rfl
      have hTI : totalInfectivity I w t ≠ 0 := ne_of_gt hpos
      have hmul : instantaneousReproduction β t * totalInfectivity I w t = I t := by
        rw [← hfactor, hrenewal t]
      exact eq_div_of_mul_eq hTI hmul
    have havg : ∀ t, caseReproduction β t =
        ∫ τ in Ici (0 : ℝ), instantaneousReproduction β (t + τ) * w τ := by
      intro t
      refine integral_congr_ae ?_
      filter_upwards [hmem] with τ hτ
      exact hβR (t + τ) τ (mem_Ici.mp hτ)
    refine ⟨hβR, hquot, havg, ?_⟩
    intro r hI0 hexponential hmoment t
    have hM_nonneg_ae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ici (0 : ℝ))]
        (fun τ => Real.exp (-r * τ) * w τ) := by
      filter_upwards [hmem] with τ hτ
      exact mul_nonneg (Real.exp_pos _).le (hw τ (mem_Ici.mp hτ))
    have hM_pos : 0 < ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ := by
      have hne : (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) ≠ 0 := by
        intro hzero
        have hfz : (fun τ => Real.exp (-r * τ) * w τ) =ᵐ[volume.restrict (Ici (0 : ℝ))] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hM_nonneg_ae hmoment).mp hzero
        have hwz : w =ᵐ[volume.restrict (Ici (0 : ℝ))] 0 := by
          filter_upwards [hfz] with τ hτ
          exact (mul_eq_zero.mp hτ).resolve_left (Real.exp_pos _).ne'
        have hW0 : (∫ τ in Ici (0 : ℝ), w τ) = 0 := integral_eq_zero_of_ae hwz
        rw [hw_mass] at hW0
        exact one_ne_zero hW0
      exact lt_of_le_of_ne (integral_nonneg_of_ae hM_nonneg_ae) (Ne.symm hne)
    have hT : ∀ t, totalInfectivity I w t = I 0 * Real.exp (r * t) *
        (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) := by
      intro t
      have heq : (fun τ => I (t - τ) * w τ) =ᵐ[volume.restrict (Ici (0 : ℝ))]
          (fun τ => (I 0 * Real.exp (r * t)) * (Real.exp (-r * τ) * w τ)) := by
        filter_upwards [hmem] with τ hτ
        rw [hexponential (t - τ)]
        have hexp : Real.exp (r * (t - τ)) = Real.exp (r * t) * Real.exp (-r * τ) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      calc totalInfectivity I w t
          = ∫ τ in Ici (0 : ℝ), (I 0 * Real.exp (r * t)) * (Real.exp (-r * τ) * w τ) :=
            integral_congr_ae heq
        _ = I 0 * Real.exp (r * t) * (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) :=
            integral_const_mul _ _
    have hR_all : ∀ s, instantaneousReproduction β s =
        1 / (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) := by
      intro s
      have hTpos : 0 < totalInfectivity I w s := by
        rw [hT s]
        exact mul_pos (mul_pos hI0 (Real.exp_pos _)) hM_pos
      have hRs := hquot s hTpos
      rw [hT s, hexponential s] at hRs
      have ha : I 0 * Real.exp (r * s) ≠ 0 := (mul_pos hI0 (Real.exp_pos _)).ne'
      have hM : (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) ≠ 0 := hM_pos.ne'
      calc instantaneousReproduction β s
          = I 0 * Real.exp (r * s) / (I 0 * Real.exp (r * s) *
            (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ)) := hRs
        _ = 1 / (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) := by
            rw [div_eq_div_iff (mul_ne_zero ha hM) hM, one_mul]
    have hRc : caseReproduction β t =
        1 / (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) := by
      calc caseReproduction β t
          = ∫ τ in Ici (0 : ℝ), instantaneousReproduction β (t + τ) * w τ := havg t
        _ = ∫ τ in Ici (0 : ℝ),
              (1 / (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ)) * w τ := by
            refine integral_congr_ae ?_
            filter_upwards [hmem] with τ hτ
            rw [hR_all (t + τ)]
        _ = 1 / (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) := by
            rw [integral_const_mul, hw_mass, mul_one]
    have hmgf : ProbabilityTheory.mgf id (generationIntervalMeasure w) (-r) =
        ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ := by
      have hAE : AEMeasurable (fun τ => ENNReal.ofReal (w τ))
          (volume.restrict (Ici (0 : ℝ))) :=
        hw_integrable.integrable.aemeasurable.ennreal_ofReal
      have htop : ∀ᵐ τ ∂(volume.restrict (Ici (0 : ℝ))), ENNReal.ofReal (w τ) < ⊤ :=
        ae_of_all _ fun _ => ENNReal.ofReal_lt_top
      have hid : (fun ω => Real.exp (-r * id ω)) = (fun ω => Real.exp (-r * ω)) := rfl
      unfold ProbabilityTheory.mgf
      unfold generationIntervalMeasure
      rw [hid, integral_withDensity_eq_integral_toReal_smul₀ hAE htop]
      refine integral_congr_ae ?_
      filter_upwards [hmem] with τ hτ
      rw [ENNReal.toReal_ofReal (hw τ (mem_Ici.mp hτ)), smul_eq_mul, mul_comm]
    have hRN : MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
        (generationIntervalMeasure w) r =
        (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ)⁻¹ := by
      unfold MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
      rw [hmgf]
    refine ⟨?_, hRc, ?_⟩
    · rw [hR_all t, hRc]
    · rw [hRc, hRN, one_div]
  · intro I Φ w β hI hβ hw hw_summable hw_mass hseparable hpast hforward hrenewal
    have hR_eq : ∀ t, binnedInstantaneousReproduction β t = Φ t := by
      intro t
      calc binnedInstantaneousReproduction β t
          = ∑' j : ℕ, Φ t * w (j + 1) := by
            apply tsum_congr
            intro j
            exact hseparable t (j + 1) (Nat.le_add_left 1 j)
        _ = Φ t * ∑' j : ℕ, w (j + 1) := tsum_mul_left
        _ = Φ t := by rw [hw_mass, mul_one]
    have hβR : ∀ t j, 1 ≤ j →
        β t j = binnedInstantaneousReproduction β t * w j := by
      intro t j hj
      rw [hR_eq t, hseparable t j hj]
    have hquot : ∀ t, 0 < binnedTotalInfectivity I w t →
        binnedInstantaneousReproduction β t = I t / binnedTotalInfectivity I w t := by
      intro t hpos
      have hfactor : (∑' j : ℕ, β t (j + 1) * I (t - (j + 1 : ℕ))) =
          binnedInstantaneousReproduction β t * binnedTotalInfectivity I w t := by
        calc (∑' j : ℕ, β t (j + 1) * I (t - (j + 1 : ℕ)))
            = ∑' j : ℕ, binnedInstantaneousReproduction β t *
              (I (t - (j + 1 : ℕ)) * w (j + 1)) := by
              apply tsum_congr
              intro j
              rw [hβR t (j + 1) (Nat.le_add_left 1 j)]
              ring
          _ = binnedInstantaneousReproduction β t * binnedTotalInfectivity I w t := by
              rw [tsum_mul_left]
              rfl
      have hTI : binnedTotalInfectivity I w t ≠ 0 := ne_of_gt hpos
      have hmul : binnedInstantaneousReproduction β t * binnedTotalInfectivity I w t = I t := by
        rw [← hfactor, hrenewal t]
      exact eq_div_of_mul_eq hTI hmul
    have havg : ∀ t, binnedCaseReproduction β t = ∑' j : ℕ,
        w (j + 1) * binnedInstantaneousReproduction β (t + (j + 1 : ℕ)) := by
      intro t
      apply tsum_congr
      intro j
      rw [hβR (t + (j + 1 : ℕ)) (j + 1) (Nat.le_add_left 1 j)]
      ring
    have hsum : ∀ t, (∀ j : ℕ, 0 < binnedTotalInfectivity I w (t + (j + 1 : ℕ))) →
        binnedCaseReproduction β t = ∑' j : ℕ, w (j + 1) * I (t + (j + 1 : ℕ)) /
          binnedTotalInfectivity I w (t + (j + 1 : ℕ)) := by
      intro t hpos
      calc binnedCaseReproduction β t
          = ∑' j : ℕ, w (j + 1) * binnedInstantaneousReproduction β (t + (j + 1 : ℕ)) :=
            havg t
        _ = ∑' j : ℕ, w (j + 1) * I (t + (j + 1 : ℕ)) /
            binnedTotalInfectivity I w (t + (j + 1 : ℕ)) := by
            apply tsum_congr
            intro j
            rw [hquot (t + (j + 1 : ℕ)) (hpos j), mul_div_assoc]
    exact ⟨hquot, havg, hsum⟩

end WantedExt.Biology.Epidemiology
