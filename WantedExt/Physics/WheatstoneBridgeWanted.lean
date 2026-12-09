/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Circuits.LinearMNAStamping

/-! # Wheatstone bridge with an oriented open-circuit reading -/

namespace WantedExt.Physics

open PhyslibExt.Circuits.LinearMNAStamping

/-- An unloaded Wheatstone bridge with positive ohmic resistances `A`, `B`, `C`, `D`
and an ideal DC source of arbitrary real voltage `E` has leg currents `E / (A + B)`
and `E / (C + D)`. Its midpoint potentials are the drops across the bottom arms,
`E * B / (A + B)` and `E * D / (C + D)`, so the left-minus-right reading is
`E * (B / (A + B) - D / (C + D))`. Reversing the ordered detector terminals
negates the reading. Four equal arms give two midpoint potentials `E / 2` and zero output.

Nodes `0`, `1`, `2`, `3` are ground, top rail, left midpoint, right midpoint.
Branches `0`, `1`, `2`, `3` are respectively the arms `A`, `B`, `C`, `D`, oriented
from top to midpoint and midpoint to ground; branch `4` is the ideal voltage source,
oriented from top to ground. The branch-equation hypothesis uses constant DC data,
zero external nodal injections and no capacitor or inductor branches. There is no
detector branch, hence no detector current coupling the legs; a loaded detector is
outside this model. `Vout p n` is the potential at the first terminal minus that
at the second.

Sources: Bryan Lizon and Joseph Wu, *A Basic Guide to Bridge Measurements*,
rev. A (March 2024), §1, figures 1-2 and 1-3,
https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf;
Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning*
(Analog Devices, 1999), §2, figure 2.3;
Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, *Bridge Circuits*,
https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/. -/
public theorem_wanted wheatstoneBridge_outputVoltage
    (E A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (v : Fin 4 → ℝ) (vb i : Fin 5 → ℝ)
    (hbridge : satisfiesBranchEquations
      (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
      {0, 1, 2, 3} ∅ ∅ {4} ![A, B, C, D, 0] 0 0 ![0, 0, 0, 0, E]
      0 0 (fun _ => v) (fun _ => vb) (fun _ => i)) :
    let Vout : Fin 4 → Fin 4 → ℝ := fun p n => v p - v n
    v 1 = E ∧
      (i 0 = E / (A + B) ∧ i 1 = E / (A + B)) ∧
      (i 2 = E / (C + D) ∧ i 3 = E / (C + D)) ∧
      (v 2 = B * i 1 ∧ v 3 = D * i 3) ∧
      (v 2 = E * B / (A + B) ∧ v 3 = E * D / (C + D)) ∧
      Vout 2 3 = E * (B / (A + B) - D / (C + D)) ∧
      Vout 3 2 = -Vout 2 3 ∧
      (A = B ∧ A = C ∧ A = D → v 2 = E / 2 ∧ v 3 = E / 2 ∧ Vout 2 3 = 0)

end WantedExt.Physics
