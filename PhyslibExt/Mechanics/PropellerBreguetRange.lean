/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.AircraftPerformance

import Mathlib.Tactic.FieldSimp

/-!
# Breguet range of a propeller-driven aircraft

The range law for a steady level cruise with constant propeller efficiency.

## i. Overview

On a cruise interval `[0, T]` with `T ≥ 0`, the weight `W` stays positive and drops strictly
between the endpoints. The air speed `V`, lift-to-drag ratio `Λ`, propeller efficiency
`η ∈ (0, 1]`, and power-specific fuel consumption `c > 0` are constant, with `V, Λ > 0`.
Level-flight force balance gives `D = W / Λ`; the shaft power `P` satisfies `η * P = D * V`.
The burn law `W' = -c * P` is then the thrust-specific cruise law with coefficient `c * V / η`.
The air-path coordinate satisfies `s' = V`; the range is `s T - s 0`, not a ground range.

## ii. Key results

* `AircraftPerformance.propeller_cruise_range_eq` proves the power-specific Breguet range
  by applying `AircraftPerformance.cruise_range_eq`.

## iii. Table of contents

* A. Propeller cruise range

## iv. References

* John D. Anderson, Jr., *Aircraft Performance and Design*, WCB/McGraw-Hill, 1999,
  §5.13.1, Eq. (5.153), p. 296.
-/

public section

namespace AircraftPerformance

/-! ## A. Propeller cruise range -/

/-- **Breguet range of a propeller-driven aircraft.** On `[0, T]` with `T ≥ 0`, let `W` be
positive throughout, with `0 < W T < W 0`. In steady level cruise at constant air speed `V > 0`
and constant lift-to-drag ratio `Λ > 0`, the balances of lift with weight and thrust with drag
are expressed by `D t = W t / Λ` and `η * P t = D t * V`, where `P` is shaft power and the
constant propeller efficiency `η` satisfies `0 < η ≤ 1`. For constant fuel weight per unit shaft
energy `c > 0`, assume `W' = -c * P` and `s' = V` throughout the closed interval (ordinary
derivatives). Then the air-path distance `s T - s 0` equals `η / c * Λ * Real.log (W 0 / W T)`.
The denominators and the argument of the natural logarithm are positive. This is the air-path
form of Eq. (5.153) in John D. Anderson, Jr., *Aircraft Performance and Design*, §5.13.1, p. 296,
for arbitrary endpoint weights `0 < W T < W 0`. Anderson gives the ground range in still air,
from full to empty tanks; the endpoints here need not coincide with those fuel states. -/
theorem propeller_cruise_range_eq {W D P s : ℝ → ℝ} {V Λ η c T : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hη : η ∈ Set.Ioc 0 1) (hc : 0 < c) (hT : 0 ≤ T)
    (_hWend : W T ∈ Set.Ioo 0 (W 0)) (hWpos : ∀ t ∈ Set.Icc 0 T, 0 < W t)
    (hdrag : ∀ t ∈ Set.Icc 0 T, D t = W t / Λ)
    (hshaft : ∀ t ∈ Set.Icc 0 T, η * P t = D t * V)
    (hburn : ∀ t ∈ Set.Icc 0 T, HasDerivAt W (-c * P t) t)
    (hdistance : ∀ t ∈ Set.Icc 0 T, HasDerivAt s V t) :
    s T - s 0 = η / c * Λ * Real.log (W 0 / W T) := by
  have hcW : 0 < c * V / η := div_pos (mul_pos hc hV) hη.1
  have hfuel : ∀ t ∈ Set.Icc 0 T, HasDerivAt W (-(c * V / η) * W t / Λ) t := by
    intro t ht
    have hP : P t = (W t / Λ) * V / η := by
      rw [eq_div_iff hη.1.ne', mul_comm (P t), hshaft t ht, hdrag t ht]
    convert hburn t ht using 1
    rw [hP]
    field_simp [hη.1.ne', hΛ.ne']
  rw [cruise_range_eq hcW hΛ hT hfuel (hWpos 0 ⟨le_rfl, hT⟩) hdistance, breguetDuration]
  field_simp [hc.ne', hV.ne', hη.1.ne']

end AircraftPerformance
