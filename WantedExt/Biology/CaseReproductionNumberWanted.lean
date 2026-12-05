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

/-- Instantaneous reproduction at calendar time `t`, with infection age `τ`. -/
noncomputable def instantaneousReproduction (β : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), β t τ

/-- Case reproduction for an individual infected at calendar time `t`. -/
noncomputable def caseReproduction (β : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), β (t + τ) τ

/-- Past incidence weighted by the generation-time density. -/
noncomputable def totalInfectivity (I w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), I (t - τ) * w τ

/-- The generation-interval measure with density `w` on the nonnegative half-line. -/
noncomputable def generationIntervalMeasure (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).withDensity (fun τ => ENNReal.ofReal (w τ))

/-- Instantaneous reproduction for binned incidence, summing over positive lags. -/
noncomputable def binnedInstantaneousReproduction (β : ℤ → ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, β t (j + 1)

/-- Case reproduction for binned incidence, summing over positive lags. -/
noncomputable def binnedCaseReproduction (β : ℤ → ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, β (t + (j + 1 : ℕ)) (j + 1)

/-- Past binned incidence weighted by the generation-time mass at each positive lag. -/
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

The binned refinement assumes its own separable renewal kernel and a normalized
mass function on positive integer lags. It gives the incidence quotient, the
forward weighted sum, and the sum of weighted incidence quotients when all the
future denominators involved are positive. Calendar time is integer-valued, so
subtraction does not truncate at zero. Integrability of weighted past incidence
and forward infectiousness, and their discrete summability counterparts, explicitly
express the finiteness needed for these reproduction numbers and averages.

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
