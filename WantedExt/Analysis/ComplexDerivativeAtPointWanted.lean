/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Closure

@[expose] public section

namespace WantedExt.Analysis.ComplexDerivativeAtPointWanted

def IsComplexDerivativeAt (G : Set ℂ) (f : G → ℂ) (z0 : G) (w : ℂ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ (δ : ℝ), 0 < δ ∧ ∀ (z : G),
    0 < ‖(z : ℂ) - (z0 : ℂ)‖ →
    ‖(z : ℂ) - (z0 : ℂ)‖ < δ →
    ‖(f z - f z0) / ((z : ℂ) - (z0 : ℂ)) - w‖ < ε

def ComplexDifferentiableAt (G : Set ℂ) (f : G → ℂ) (z0 : G) : Prop :=
  ∃ w : ℂ, IsComplexDerivativeAt G f z0 w

/-- **Complex derivative at a point.** Let `G ⊆ ℂ`, `f : G → ℂ`, and `z0 ∈ interior G`
(so some open disk `Metric.ball z0 r ⊆ G`). Then `f` is differentiable at `z0` when the
difference quotient `(f z - f z0) / (z - z0)` has a limit as `z → z0`; this limit is the
derivative `f'(z0)`. Explicitly, `f'(z0) = w` means: for every `ε > 0` there is `δ > 0`
such that `‖(f z - f z0) / (z - z0) - w‖ < ε` for all `z : G` with `0 < ‖z - z0‖ < δ`.

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course
in Complex Analysis*, edition 1.6 (August 2025), Definition 2.2.1, §2.2, p. 26, with the
limit of Definition 2.1.2, §2.1, p. 22, <https://matthbeck.github.io/papers/complex.pdf>. -/
public def_wanted complexDerivativeAtPoint (G : Set ℂ) (f : G → ℂ) (z0 : G)
    (hz0 : (z0 : ℂ) ∈ interior G)
    (hdiff : ComplexDifferentiableAt G f z0) :
    {w : ℂ // IsComplexDerivativeAt G f z0 w}

end WantedExt.Analysis.ComplexDerivativeAtPointWanted
