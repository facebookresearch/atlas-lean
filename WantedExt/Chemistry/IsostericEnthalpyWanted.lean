/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Adsorption.IsostericEnthalpy

/-! # Isosteric enthalpy of adsorption -/

namespace WantedExt.Chemistry

open Domains.Chemistry.Adsorption.IsostericEnthalpy

/-- Fix a loading `n`, a positive gas constant `R`, and equilibrium pressures `p n T` in one
fixed unit, positive and differentiable at every positive absolute temperature. The isosteric
enthalpy is `R` times the slope of log pressure against reciprocal temperature at fixed loading,
and the isosteric heat is its negative.

Two distinct positive temperatures give the secant estimate
`-R * log (p n T₂ / p n T₁) * (T₁ * T₂) / (T₂ - T₁)`. This average slope equals the local
enthalpy at some strictly intermediate temperature. If log pressure is affine in reciprocal
temperature throughout the closed measurement interval, equality holds at every strictly
intermediate temperature. Both measurement orders are covered. Differentiability at all positive
temperatures supplies the endpoint continuity needed for the mean value theorem.

For exothermic physisorption, a strictly positive pressure derivative gives negative enthalpy
and positive heat. Strictly increasing pressure alone need not give a strictly positive derivative.
Identifying the slope with thermodynamic adsorption enthalpy via Clausius–Clapeyron assumes an
ideal gas phase and negligible molar volume of the adsorbed phase; this identification is not
derived here.

Sources: A. Nuhnen and C. Janiak, “A practical guide to calculate the isosteric heat/enthalpy
of adsorption via adsorption isotherms in metal–organic frameworks, MOFs”, *Dalton Transactions*
49 (2020), 10295–10307, Eq. (1) and approximations (i)–(ii),
https://doi.org/10.1039/d0dt01784a; L. J. Murray, M. Dincă and J. R. Long, “Hydrogen storage
in metal–organic frameworks”, *Chemical Society Reviews* 38 (2009), 1294–1314,
section “Design principles for an optimal H2 adsorbent”, https://doi.org/10.1039/b802256a. -/
public theorem_wanted isosteric_enthalpy_of_adsorption (R : ℝ) (hR : 0 < R)
    (p : ℝ → ℝ → ℝ) (n : ℝ) (hp : ∀ T : ℝ, 0 < T → 0 < p n T)
    (hd : ∀ T : ℝ, 0 < T → DifferentiableAt ℝ (p n) T) :
    (∀ T : ℝ, 0 < T →
      isostericEnthalpy R (p n) T =
        R * deriv (fun u => Real.log (p n (1 / u))) (1 / T) ∧
      isostericHeat R (p n) T = -isostericEnthalpy R (p n) T) ∧
    (∀ T₁ T₂ : ℝ, 0 < T₁ → 0 < T₂ → T₁ ≠ T₂ →
      let Hsec := secantIsostericEnthalpy R T₁ T₂ (p n T₁) (p n T₂)
      Hsec = -R * Real.log (p n T₂ / p n T₁) * (T₁ * T₂) / (T₂ - T₁) ∧
      (∃ T ∈ Set.Ioo (min T₁ T₂) (max T₁ T₂), Hsec = isostericEnthalpy R (p n) T) ∧
      ∀ a b : ℝ, (∀ T ∈ Set.uIcc T₁ T₂, Real.log (p n T) = a + b * (1 / T)) →
        ∀ T ∈ Set.Ioo (min T₁ T₂) (max T₁ T₂), Hsec = isostericEnthalpy R (p n) T) ∧
    ∀ T : ℝ, 0 < T → 0 < deriv (p n) T →
      isostericEnthalpy R (p n) T < 0 ∧ 0 < isostericHeat R (p n) T

end WantedExt.Chemistry
