/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Mechanics.AircraftPerformance

namespace WantedExt.Physics

/-- The Breguet range of an idealized propeller-driven aircraft in steady level cruise is
`R = (ηp / c) * Λ * Real.log (W₀ / W₁)`. On the finite cruise interval `[0, t₁]`, the constant
positive airspeed is `V`, lift `L` equals positive weight `W`, thrust `T` equals drag `D`, and the
constant lift-to-drag ratio is `Λ > 0`. The constant propeller efficiency satisfies `0 < ηp ≤ 1`,
shaft power `P` satisfies `ηp * P t = D t * V`, and fuel consumption satisfies
`W' t = -c * P t`, where `c > 0` is fuel weight per unit energy. Drag and shaft power may vary
with time. The endpoint weights satisfy `0 < W₁ < W₀`; `s` measures air-path distance and
`R = s t₁ - s 0`.

The fuel law specializes `AircraftPerformance.cruise_range_eq` with `cW = c * V / ηp`;
`AircraftPerformance.breguetDuration` then gives the stated range after cancellation of `V`.

Source: J. D. Anderson, *Aircraft Performance and Design*, McGraw-Hill, 1999. -/
public theorem_wanted breguet_propeller_range
    (W L D T P s : ℝ → ℝ) (V c Λ ηp t₁ W₀ W₁ R : ℝ)
    (hV : 0 < V) (hc : 0 < c) (hΛ : 0 < Λ)
    (hηp : 0 < ηp) (hηp_le_one : ηp ≤ 1) (ht₁ : 0 ≤ t₁)
    (hW_pos : ∀ t ∈ Set.Icc 0 t₁, 0 < W t)
    (hLift : ∀ t ∈ Set.Icc 0 t₁, L t = W t)
    (hThrust : ∀ t ∈ Set.Icc 0 t₁, T t = D t)
    (hLiftToDrag : ∀ t ∈ Set.Icc 0 t₁, L t = Λ * D t)
    (hPower : ∀ t ∈ Set.Icc 0 t₁, ηp * P t = D t * V)
    (hFuel : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt W (-c * P t) t)
    (hSpeed : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt s V t)
    (hW₀ : W 0 = W₀) (hW₁ : W t₁ = W₁)
    (hW₁_pos : 0 < W₁) (hDecrease : W₁ < W₀)
    (hRange : R = s t₁ - s 0) :
    R = (ηp / c) * Λ * Real.log (W₀ / W₁)

end WantedExt.Physics
