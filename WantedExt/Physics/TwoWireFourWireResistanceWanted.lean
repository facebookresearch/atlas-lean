/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Circuits.LinearMNAStamping

namespace WantedExt.Physics

open PhyslibExt.Circuits.LinearMNAStamping

/-- Two-wire and ideal four-wire resistance readings for a signed nonzero DC current.

The force path is `0 → 1 → 2 → 3`, with resistances `r₁, Rx, r₂`; the specimen lies
between nodes `1` and `2`. Separate sense leads `4 → 1` and `2 → 5` have arbitrary
finite real resistances `s₁, s₂` and carry zero current. All five branches obey the
existing ohmic branch equations, with no offsets and no internal current injection.
Voltages are entry-side potential minus return-side potential.

For `I ≠ 0`, `Rx > 0` and finite nonnegative force-lead resistances, the outer-terminal
voltage is `V₂ = I * r₁ + I * Rx + I * r₂`. Both sense-lead drops vanish, and the ideal
meter voltage is `V₄ = I * Rx`. Thus `V₂ / I = Rx + r₁ + r₂` and `V₄ / I = Rx`;
the two-wire excess is strictly positive exactly when `r₁ + r₂ > 0`.
More generally, dividing the drop between any ordered pair of force-path terminals
by `I` gives the sum of the intervening resistances. This includes a force-lead drop
when a voltage contact is moved across that lead. A finite-input meter that draws
current is outside the zero-sense-current hypotheses.

Kuphaldt describes the two-wire loop and separate Kelvin potential leads. The exact identities here
assume zero sense current; the source does not prove the strict-excess equivalence or the formula
for all force-terminal pairs in path order.

Source: Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
“Kelvin (4-wire) Resistance Measurement”,
https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/kelvin-resistance-measurement/. -/
public theorem_wanted twoWireFourWire_resistance
    (I Rx r₁ r₂ s₁ s₂ : ℝ)
    (hI : I ≠ 0) (hRx : 0 < Rx) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (v : ℝ → Fin 6 → ℝ) (vb : ℝ → Fin 5 → ℝ)
    (hCircuit : satisfiesBranchEquations
      (physicalIncidence
        (![0, 1, 2, 4, 2] : Fin 5 → Fin 6)
        (![1, 2, 3, 1, 5] : Fin 5 → Fin 6))
      Finset.univ ∅ ∅ ∅ ![r₁, Rx, r₂, s₁, s₂] 0 0 0 3
      (fun _ => ![I, 0, 0, -I, 0, 0])
      v vb (fun _ => ![I, I, I, 0, 0])) :
    ∀ t : ℝ,
      let V₂ := v t 0 - v t 3
      let V₄ := v t 4 - v t 5
      let Rforce : Fin 3 → ℝ := ![r₁, Rx, r₂]
      V₂ = I * r₁ + I * Rx + I * r₂ ∧
      (vb t 3 = 0 ∧ vb t 4 = 0) ∧
      V₄ = I * Rx ∧
      V₂ / I = Rx + r₁ + r₂ ∧
      V₄ / I = Rx ∧
      (Rx < V₂ / I ↔ 0 < r₁ + r₂) ∧
      ∀ a b : Fin 4, a ≤ b →
        (v t (Fin.castLE (by decide) a) - v t (Fin.castLE (by decide) b)) / I =
          ∑ e ∈ (Finset.univ : Finset (Fin 3)).filter
            (fun e => a.val ≤ e.val ∧ e.val < b.val), Rforce e

end WantedExt.Physics
