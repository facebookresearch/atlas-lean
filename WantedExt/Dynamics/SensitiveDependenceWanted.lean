/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.MetricSpace.Defs
public import MathlibExt.Dynamics.Preperiodic

@[expose] public section

namespace Function

/-- **Sensitive dependence on initial conditions.** For a continuous self-map `f` of a
metric space `X`, sensitive dependence is the proposition that there exists a separation
distance `δ > 0` such that, for every `x : X` and radius `ε > 0`, there are `y : X` and
`n : ℕ` with `n > 0`, `dist x y < ε`, and `dist (f^[n] x) (f^[n] y) > δ`.
The nearby-point condition is expressed as `y ∈ Metric.ball x ε`.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.3,
pp. 295–296, definition immediately before (11.9)
(https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=306). -/
public def_wanted sensitiveDependence {X : Type*} [MetricSpace X]
    (f : X → X) (hf : Continuous f) :
    { sensitive : Prop // sensitive ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ ε : ℝ, 0 < ε →
        ∃ y : X, ∃ n : ℕ, 0 < n ∧ y ∈ Metric.ball x ε ∧
          δ < dist (f^[n] x) (f^[n] y) }

end Function
