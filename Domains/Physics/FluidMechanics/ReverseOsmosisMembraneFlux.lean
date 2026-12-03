/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Reverse-osmosis membrane flux

With positive permeance, the stipulated solvent flux is positive exactly when the pressure drop
exceeds the osmotic pressure drop. Independently, a separator with no storage or reaction is
modeled by routing each of finitely many feed contributions unchanged to exactly one of two
outlets. This gives a balance for each component without using the solvent flux law.

## References

- Monica Lamm and Laura Jarboe, *Chemical Engineering Separations: A Handbook for Students*,
  LibreTexts, §1.6, “Reverse Osmosis”, equation (29.4), for the constitutive law.
  <https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Chemical_Engineering_Separations%3A_A_Handbook_for_Students_(Lamm_and_Jarboe)/01%3A_Chapters/1.06%3A_Membranes#Reverse_Osmosis>
-/

open scoped BigOperators

namespace Domains.Physics.FluidMechanics

/-- **Reverse-osmosis membrane flux.** Take the solvent molar flux to be
$N_A = (P_{M_A}/l_M)(\Delta P - \Delta\pi)$, where `Pₘ` is the solvent permeability,
`lₘ` is the membrane thickness, and `ΔP` and `Δπ` are the transmembrane and osmotic pressure
pressure drops. For real inputs with $P_{M_A}/l_M > 0$, $N_A > 0$ (flow from feed to permeate) if
and only if $\Delta P > \Delta\pi$. The osmotic term has coefficient one; zero thickness is
excluded by positive permeance since Lean sets division by zero to zero.

Separately, model a separator without storage or reaction by partitioning the finite set `feed`
of contributions into disjoint `retentate` and `permeate` sets. Each contribution carries the
same real mass-flow rate `rate i c` for component `c` before and after routing. For every
component, its feed rate is the sum of its rates in the two outlets, with empty sums zero.
The balance does not use the flux law. No solute transport, partial rejection, or concentration
polarization law is stated.

Source for the flux law: Monica Lamm and Laura Jarboe, *Chemical Engineering Separations: A
Handbook for Students*, LibreTexts, §1.6, “Reverse Osmosis”, equation (29.4). -/
public theorem reverse_osmosis_membrane_flux :
    (∀ Pₘ lₘ ΔP Δπ : ℝ, 0 < Pₘ / lₘ →
      (0 < (Pₘ / lₘ) * (ΔP - Δπ) ↔ Δπ < ΔP)) ∧
    (∀ {ι κ : Type*} [DecidableEq ι] (feed retentate permeate : Finset ι),
      Disjoint retentate permeate → retentate ∪ permeate = feed →
      ∀ (rate : ι → κ → ℝ) (c : κ),
        (∑ i ∈ feed, rate i c) =
          (∑ i ∈ retentate, rate i c) + (∑ i ∈ permeate, rate i c)) := by
  constructor
  · intro Pₘ lₘ ΔP Δπ hK
    exact (mul_pos_iff_of_pos_left hK).trans sub_pos
  · intro ι κ _ feed retentate permeate hdisjoint hfeed rate c
    rw [← hfeed, Finset.sum_union hdisjoint]

end Domains.Physics.FluidMechanics
