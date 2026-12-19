/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Circuits.WheatstoneBridge

open PhyslibExt.Circuits.LinearMNAStamping
open Matrix

namespace WantedExt.Physics.WheatstoneBridgeBalanceWanted

/-- **Wheatstone bridge balance.** An open-detector DC bridge has strictly positive real
resistances `A`, `B` on the left (top to bottom) and `C`, `D` on the right, and a common
real top-to-bottom excitation `E ≠ 0`. Nodes `0`, `1`, `2`, `3` are ground, top rail,
left midpoint and right midpoint. Branches `0`, `1`, `2`, `3` are the respective resistor
arms, oriented from top to midpoint and midpoint to ground; branch `4` is the ideal
source, oriented from top to ground. The real node potentials `v`, branch voltages `vb`
and currents `i` satisfy the branch equations with constant DC data, zero external
nodal injection, ground potential zero and no capacitor, inductor or detector branches.

The left-minus-right output `v 2 - v 3` is zero if and only if $BC = AD$,
equivalently $A/B = C/D$. A null reading identifies $B = AD/C$.

Sources: Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
[Bridge Circuits](https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/);
Bryan Lizon and Joseph Wu,
[*A Basic Guide to Bridge Measurements*](https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf),
rev. A (March 2024), §1, figure 1-3;
Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning*
(Analog Devices, 1999), §2, figure 2.3. -/
public theorem_wanted wheatstoneBridge_balance
    (E A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hE : E ≠ 0) (v : Fin 4 → ℝ) (vb i : Fin 5 → ℝ)
    (hbridge : satisfiesBranchEquations
      (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
      {0, 1, 2, 3} ∅ ∅ {4} ![A, B, C, D, 0] 0 0 ![0, 0, 0, 0, E]
      0 0 (fun _ => v) (fun _ => vb) (fun _ => i)) :
    (v 2 - v 3 = 0 ↔ B * C = A * D) ∧
      (B * C = A * D ↔ A / B = C / D) ∧
      (v 2 - v 3 = 0 → B = A * D / C)

end WantedExt.Physics.WheatstoneBridgeBalanceWanted
