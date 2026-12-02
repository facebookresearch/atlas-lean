/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem

/-! # Scalar model-reference adaptive tracking -/

namespace ControlTheory

open Filter MeasureTheory
open MathlibExt.Analysis.ODE.Caratheodory
open scoped Topology

/-- The scalar plant `x' = θ * x + u` tracks the stable model `xm' = -am * xm + r` under
`u = -θhat * x - am * x + r` and `θhat' = γ * x * (x - xm)`, for `am > 0` and `γ > 0`.
A bounded reference integrable on every compact time interval is allowed, in particular
one with jumps that is piecewise continuous. The model uses the linear Carathéodory
solution predicate; the other equations are expressed by integration from zero on
locally absolutely continuous trajectories. Uniqueness concerns only nonnegative times.
All three trajectories and the input are bounded, and the tracking error tends to zero.
No convergence of the parameter estimate to `θ` is asserted.

The adaptive law and its implication are derived in the roadmap article. Farkas and
Wegner, [*Variations on Barbălat's lemma*](https://arxiv.org/abs/1411.1611), Theorem 1,
supply the convergence lemma used in the roadmap's argument, not the adaptive law. -/
public theorem_wanted scalar_model_reference_adaptive_tracking
    (θ am γ x₀ xm₀ θhat₀ : ℝ) (ham : 0 < am) (hγ : 0 < γ) (r : ℝ → ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hbounded : ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → |r t| ≤ R) :
    let u (x θhat : ℝ → ℝ) (t : ℝ) := -θhat t * x t - am * x t + r t
    let solution (x xm θhat : ℝ → ℝ) :=
      (∀ T : ℝ, 0 ≤ T →
        IsSolution ((-am) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
          0 T r xm₀ xm ∧
        AbsolutelyContinuousOnInterval x 0 T ∧ AbsolutelyContinuousOnInterval θhat 0 T) ∧
      (∀ t : ℝ, 0 ≤ t →
        x t = x₀ + ∫ s in 0..t, (θ * x s + u x θhat s)) ∧
      (∀ t : ℝ, 0 ≤ t →
        θhat t = θhat₀ + ∫ s in 0..t, (γ * x s * (x s - xm s)))
    ∃ x xm θhat : ℝ → ℝ,
      solution x xm θhat ∧
      (∀ x' xm' θhat' : ℝ → ℝ, solution x' xm' θhat' → ∀ t : ℝ, 0 ≤ t →
        x' t = x t ∧ xm' t = xm t ∧ θhat' t = θhat t) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        |x t| ≤ C ∧ |xm t| ≤ C ∧ |θhat t| ≤ C ∧ |u x θhat t| ≤ C) ∧
      Tendsto (fun t => x t - xm t) atTop (𝓝 0)

end ControlTheory
