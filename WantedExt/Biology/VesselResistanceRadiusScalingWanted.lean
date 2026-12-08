/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.FluidDynamics.Hydraulics.PoiseuilleSeries
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace WantedExt.Biology.VesselResistanceRadiusScalingWanted

open FluidDynamics.Hydraulics.PoiseuilleSeries

/-- Multiply the radius by a positive factor, keeping viscosity and length fixed. -/
noncomputable def scaleRadius (t : Tube) (k : ℝ) (hk : 0 < k) : Tube :=
  { t with radius := k * t.radius, radius_pos := mul_pos hk t.radius_pos }

/-- Model a vessel as a rigid, straight circular tube carrying a Newtonian incompressible
fluid in steady laminar flow. The positive viscosity, length and radius are bundled in `Tube`.
The constitutive law is the single-tube case of `poiseuille_series_pump_power`, with pressure
drop measured as inlet minus outlet. For any nonzero signed flow, resistance is pressure drop
divided by flow and equals `8 μ L / (π r⁴)`. At fixed viscosity and length, multiplying radius
by `k > 0` divides resistance by `k⁴`; at any fixed signed pressure drop it multiplies flow
by `k⁴`. Halving radius multiplies resistance by 16, and doubling divides it by 16.

This is scaling within the tube model. Blood is non-Newtonian, vessels are distensible and
branched, and arterial flow is pulsatile; this is not a claim about the measured resistance
of an arbitrary blood vessel.

Source: J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax (2022), §20.2,
"Blood Flow, Blood Pressure, and Resistance", subsection "Variables Affecting Blood Flow
and Blood Pressure",
https://openstax.org/books/anatomy-and-physiology-2e/pages/20-2-blood-flow-blood-pressure-and-resistance. -/
public theorem_wanted resistance_radius_scaling (t : Tube) :
    (∀ (Q : ℝ), Q ≠ 0 → t.drop Q / Q = t.resistance) ∧
    t.resistance = 8 * t.viscosity * t.length / (Real.pi * t.radius ^ 4) ∧
    (∀ (k : ℝ) (hk : 0 < k),
      (scaleRadius t k hk).resistance = t.resistance / k ^ 4 ∧
      ∀ (Δp Q Q' : ℝ), t.drop Q = Δp →
        ((scaleRadius t k hk).drop Q' = Δp ↔ Q' = k ^ 4 * Q)) ∧
    (scaleRadius t (1 / 2) (by norm_num)).resistance = 16 * t.resistance ∧
    (scaleRadius t 2 (by norm_num)).resistance = t.resistance / 16

end WantedExt.Biology.VesselResistanceRadiusScalingWanted
