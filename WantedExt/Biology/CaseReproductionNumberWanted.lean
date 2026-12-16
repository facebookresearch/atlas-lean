/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Case and instantaneous reproduction numbers

Case reproduction is the forward average of instantaneous reproduction under
separable infectiousness and a normalized generation-time distribution.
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
theorem_wanted caseReproduction_eq_forwardAverage :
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

end WantedExt.Biology.Epidemiology
