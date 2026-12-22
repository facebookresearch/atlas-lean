/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Schönberg–Chandrasekhar limit for isothermal stellar cores -/

open Set

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- An inert isothermal ideal-gas core of radius `Rc` and mass `Mc` in hydrostatic equilibrium:
on `[0, Rc]` the pressure `P`, density `ρ ≥ 0` and enclosed mass `m` are continuous, `m 0 = 0`,
`m Rc = Mc`, the ideal-gas law `P = ρ a_c²` holds with isothermal sound speed `a_c`, and on
`(0, Rc)` `m' = 4πr²ρ` and `P' = -G m ρ / r²`. -/
def starSCIsothermalCore (G ac Rc Mc : ℝ) (P ρ m : ℝ → ℝ) : Prop :=
  ContinuousOn P (Icc 0 Rc) ∧ ContinuousOn ρ (Icc 0 Rc) ∧ ContinuousOn m (Icc 0 Rc) ∧
  m 0 = 0 ∧ m Rc = Mc ∧ (∀ r ∈ Icc 0 Rc, 0 ≤ ρ r ∧ P r = ρ r * ac ^ 2) ∧
  ∀ r ∈ Ioo 0 Rc, HasDerivAt m (4 * Real.pi * r ^ 2 * ρ r) r ∧
    HasDerivAt P (-G * m r * ρ r / r ^ 2) r

/-- Gravitational energy of the core, `W_c = -∫₀^{Rc} G m(r) · 4πr²ρ(r) / r dr`. -/
noncomputable def starSCGravEnergy (G Rc : ℝ) (ρ m : ℝ → ℝ) : ℝ :=
  -∫ r in (0 : ℝ)..Rc, G * m r * (4 * Real.pi * r ^ 2 * ρ r) / r

/-- Surface pressure allowed by the virial theorem at core radius `R`:
`(3 Mc a_c² / R³ - α G Mc² / R⁴) / (4π)`. -/
noncomputable def starSCVirialPressure (G Mc ac α R : ℝ) : ℝ :=
  (3 * Mc * ac ^ 2 / R ^ 3 - α * G * Mc ^ 2 / R ^ 4) / (4 * Real.pi)

/-- Maximal external pressure `P_max = 2187 a_c⁸ / (1024 π α³ G³ Mc²)`. -/
noncomputable def starSCMaxPressure (G Mc ac α : ℝ) : ℝ :=
  2187 / (1024 * Real.pi * α ^ 3) * (ac ^ 8 / (G ^ 3 * Mc ^ 2))

end

/-- **Schönberg–Chandrasekhar limit.** Let an isothermal ideal-gas core of mass `Mc > 0` and
radius `Rc > 0` be in hydrostatic equilibrium, and define its structure constant `α` by
`W_c = -α G Mc² / Rc`. Then `α > 0`, the virial theorem with surface pressure
`4π Rc³ P(Rc) = 3 Mc a_c² - α G Mc² / Rc` holds, and `P(Rc) ≤ P_max`; `P_max` is the maximum over
`R > 0` of the virial pressure, attained at `R* = 4αGMc/(9a_c²)`. If moreover
`a_c² = k_B T_c / (μ_c m_u)` and the envelope fixes the boundary pressure
`P(Rc) = β (k_B T_c / (μ_e m_u))⁴ / (G³ M²)` for a star of mass `M`, then the core mass fraction
satisfies `Mc / M ≤ (2187 / (1024 π α³ β))^{1/2} (μ_e / μ_c)²`.

The numerical value `0.37` of the composite Schönberg–Chandrasekhar models is not stated here.

Source: M. Schönberg and S. Chandrasekhar, "On the evolution of the main-sequence stars",
Astrophys. J. 96 (1942), 161–172, <https://doi.org/10.1086/144444>. -/
public theorem_wanted schonberg_chandrasekhar_limit (G Mc Rc ac : ℝ) (hG : 0 < G)
    (hMc : 0 < Mc) (hRc : 0 < Rc) (hac : 0 < ac) (P ρ m : ℝ → ℝ)
    (hcore : starSCIsothermalCore G ac Rc Mc P ρ m) :
    let α : ℝ := -starSCGravEnergy G Rc ρ m * Rc / (G * Mc ^ 2)
    0 < α ∧
    4 * Real.pi * Rc ^ 3 * P Rc = 3 * Mc * ac ^ 2 - α * G * Mc ^ 2 / Rc ∧
    P Rc ≤ starSCMaxPressure G Mc ac α ∧
    (∀ R : ℝ, 0 < R → starSCVirialPressure G Mc ac α R ≤ starSCMaxPressure G Mc ac α) ∧
    starSCVirialPressure G Mc ac α (4 * α * G * Mc / (9 * ac ^ 2)) =
      starSCMaxPressure G Mc ac α ∧
    ∀ (M kB Tc μc μe mu β : ℝ), 0 < M → 0 < kB → 0 < Tc → 0 < μc → 0 < μe → 0 < mu →
      0 < β → ac ^ 2 = kB * Tc / (μc * mu) →
      P Rc = β * (kB * Tc / (μe * mu)) ^ 4 / (G ^ 3 * M ^ 2) →
      Mc / M ≤ Real.sqrt (2187 / (1024 * Real.pi * α ^ 3 * β)) * (μe / μc) ^ 2

end WantedExt.Physics.CompactStars
