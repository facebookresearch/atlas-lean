/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Circuits.LinearMNAStamping

namespace WantedExt.Physics.OneActiveArmBridgeWanted

open PhyslibExt.Circuits.LinearMNAStamping
open Filter Topology

/-- **Exact response and local slope of a one-active-arm bridge.** Let \(R>0\) and
\(E\in\mathbb R\). For every resistance change \(d>-R\), the unloaded bridge has
upper-left, lower-left, upper-right and lower-right resistances \(R,R+d,R,R\).
Nodes \(0,1,2,3\) are ground, top, left midpoint and right midpoint; branches
\(0,1,2,3\) are the four arms, oriented downwards, and branch \(4\) is the ideal
source of constant voltage \(E\), oriented from top to ground. The node potentials,
branch voltages and branch currents satisfy the constant DC branch equations with
zero external nodal injections and no capacitor, inductor or detector branch.

With \(V(d)=v_d(2)-v_d(3)\) and \(V_{\rm rev}(d)=v_d(3)-v_d(2)\), for every
\(d>-R\) the denominators \(2R+d\) and \(4R+2d\) are positive, the left and right
midpoint potentials are \(E(R+d)/(2R+d)\) and \(E/2\), and
\(V(d)=Ed/(4R+2d)\). At balance, \(V(0)=0\) and \(V'(0)=E/(4R)\).
For nonzero \(d>-R\), \([V(d)-V(0)]/d=E/(4R+2d)\), and the difference quotient
converges to \(E/(4R)\) as \(d\to0\). The tangent approximation is \(Ed/(4R)\):
\([V(d)-Ed/(4R)]/d\to0\) as \(d\to0\) through nonzero values.
For \(E>0\) and \(d>0\), \(V(d)<Ed/(4R)\). For every \(d>-R\),
\(V_{\rm rev}(d)=-V(d)\), and \(V_{\rm rev}'(0)=-E/(4R)\).

Sources: Bryan Lizon and Joseph Wu, *A Basic Guide to Bridge Measurements*,
rev. A (March 2024), §2.1.1, figure 2-1 and equations (3)–(4),
https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf;
Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning*
(Analog Devices, 1999), §2, figure 2.4(A), pp. 2.4–2.5. -/
public theorem_wanted oneActiveArmBridge_response_and_slope
    (E R : ℝ) (hR : 0 < R)
    (v : ℝ → Fin 4 → ℝ) (vb i : ℝ → Fin 5 → ℝ)
    (hbridge : ∀ d : ℝ, -R < d → satisfiesBranchEquations
      (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
      {0, 1, 2, 3} ∅ ∅ {4} ![R, R + d, R, R, 0] 0 0 ![0, 0, 0, 0, E]
      0 0 (fun _ => v d) (fun _ => vb d) (fun _ => i d)) :
    let V : ℝ → ℝ := fun d => v d 2 - v d 3
    let Vrev : ℝ → ℝ := fun d => v d 3 - v d 2
    (∀ d : ℝ, -R < d →
      0 < 2 * R + d ∧ 0 < 4 * R + 2 * d ∧
      v d 2 = E * (R + d) / (2 * R + d) ∧ v d 3 = E / 2 ∧
      V d = E * d / (4 * R + 2 * d)) ∧
    V 0 = 0 ∧
    HasDerivAt V (E / (4 * R)) 0 ∧
    (∀ d : ℝ, -R < d → d ≠ 0 →
      (V d - V 0) / d = E / (4 * R + 2 * d)) ∧
    Tendsto (fun d => (V d - V 0) / d) (𝓝[≠] 0) (𝓝 (E / (4 * R))) ∧
    Tendsto (fun d => (V d - E * d / (4 * R)) / d) (𝓝[≠] 0) (𝓝 0) ∧
    (0 < E → ∀ d : ℝ, 0 < d → V d < E * d / (4 * R)) ∧
    (∀ d : ℝ, -R < d → Vrev d = -V d) ∧
    HasDerivAt Vrev (-(E / (4 * R))) 0

end WantedExt.Physics.OneActiveArmBridgeWanted
