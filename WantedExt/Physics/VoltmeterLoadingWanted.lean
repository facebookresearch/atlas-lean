/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhyslibExt.Circuits.LinearMNAStamping
public import PhyslibExt.Circuits.TheveninNortonPort

namespace WantedExt.Physics

open PhyslibExt.Circuits.LinearMNAStamping PhyslibExt.Circuits.TheveninNortonPort

/-- A finite positive meter resistance loads an ideal DC voltage divider. All voltages and
resistances are real numbers in consistent units, with `E, R₁, R₂, Rₘ > 0`.
Nodes `0, 1, 2` are ground, the upper terminal and the midpoint. The tail-positive incidence
matrix has branches from upper terminal to midpoint (`R₁`), midpoint to ground (`R₂`), midpoint
to ground (`Rₘ`) and upper terminal to ground (the ideal source of voltage `E`). There are no
capacitors, inductors or external current injections; the branch quantities are constant in time.

For port conductance `K = 1 / R₁ + 1 / R₂` and effective injection `E / R₁`, the existing
Thevenin parameters give unloaded voltage `V₀ = E * R₂ / (R₁ + R₂)` and resistance
`Rₜ = R₁ * R₂ / (R₁ + R₂)`. The measured midpoint voltage obeys current balance and equals
`V₀ * Rₘ / (Rₜ + Rₘ)`, equivalently the expanded loaded-voltage formula below. Its fractional
loss is `Rₜ / (Rₜ + Rₘ)`, with a positive unloaded voltage and `0 < Vₘ < V₀`.
The load current is directed out of the port, as in `onePort_resistiveLoad`.

In the source's example, `E = 24`, `R₁ = R₂ = 250` and `Rₘ = 10` (resistances in megohms)
give `V₀ = 12`, `Rₜ = 125` and `Vₘ = 8 / 9` volts.

Source: Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
[*Voltmeter Impact on Measured Circuit*][kuphaldt], “Voltage Divider Circuit” and
“Measured Voltage Divider”.

[kuphaldt]: https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/voltmeter-impact-measured-circuit/ -/
public theorem_wanted voltmeter_loading (E R₁ R₂ Rₘ : ℝ)
    (hE : 0 < E) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hRₘ : 0 < Rₘ)
    (v : Fin 3 → ℝ) (vb iB : Fin 4 → ℝ) :
    let B : Matrix (Fin 3) (Fin 4) ℝ :=
      !![0, -1, -1, -1; 1, 0, 0, 1; -1, 1, 1, 0]
    let K := 1 / R₁ + 1 / R₂
    let V₀ := theveninVoltage K (E / R₁)
    let Rₜ := theveninResistance K
    ∀ (hbranch : satisfiesBranchEquations B {0, 1, 2} ∅ ∅ {3}
      ![R₁, R₂, Rₘ, 0] 0 0 ![0, 0, 0, E] 0 (fun _ => 0)
      (fun _ => v) (fun _ => vb) (fun _ => iB)),
      let Vₘ := v 2
      V₀ = E * R₂ / (R₁ + R₂) ∧
      Rₜ = R₁ * R₂ / (R₁ + R₂) ∧
      (E - Vₘ) / R₁ = Vₘ / R₂ + Vₘ / Rₘ ∧
      Vₘ = V₀ * Rₘ / (Rₜ + Rₘ) ∧
      Vₘ = E * R₂ * Rₘ / (R₁ * R₂ + R₁ * Rₘ + R₂ * Rₘ) ∧
      (V₀ - Vₘ) / V₀ = Rₜ / (Rₜ + Rₘ) ∧
      0 < V₀ ∧ 0 < Vₘ ∧ Vₘ < V₀

end WantedExt.Physics
