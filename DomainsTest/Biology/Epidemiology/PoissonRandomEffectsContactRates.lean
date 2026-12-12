/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PoissonRandomEffectsContactRates

/-!
# Tests for the Poisson random-effects model of age- and location-specific contact rates

Witnesses on two age groups with rates `1` at home and `1/2` elsewhere between every pair of age
groups: the Poisson mean of a participant is `σ` times the rate, the all-locations matrix has all
entries `5/2`, and distancing by `f = 1/2` leaves `1 + 3/4 = 7/4` in every entry.
-/

open Domains.Biology.Epidemiology.PoissonRandomEffectsContactRates
open WantedExt.Biology.HierarchicalPoissonContactsWanted (ContactLocation)
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PoissonRandomEffectsContactRatesTest

/-- Rate `1` at home and `1/2` at the other three locations. -/
noncomputable def rates : ContactRates 2 := fun L _ _ => if L = .home then 1 else 1 / 2

example : contactMean (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 3) rates (0, .work, 1) = 3 / 2 := by
  simp [contactMean, rates]
  norm_num

example (a α : Fin 2) : allLocationsMatrix rates a α = 5 / 2 := by
  simp [allLocationsMatrix, locationMatrix, rates]
  norm_num

example (a α : Fin 2) : distancingMatrix rates (1 / 2) a α = 7 / 4 := by
  simp [distancingMatrix, locationMatrix, rates]
  norm_num

/-- The probability that a single participant reports no contact at all is the product of the
Poisson probabilities `exp (-σ λ)` of the three locations and two age groups' means. -/
example : contactCountLaw (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) rates {fun _ => 0} =
    ∏ x : Fin 1 × ContactLocation × Fin 2,
      ENNReal.ofReal (Real.exp (-(contactMean (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) rates x))) := by
  classical
  rw [contactCountLaw, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [poissonMeasure_singleton]

end PoissonRandomEffectsContactRatesTest
