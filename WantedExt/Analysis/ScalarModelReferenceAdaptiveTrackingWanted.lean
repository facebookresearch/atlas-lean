/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.Barbalat
public import MathlibExt.Analysis.ODE.MaximalSolution
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted

/-- Piecewise continuity on nonnegative times: finitely many possible discontinuities on
each compact interval, with finite left limits at positive times and finite right limits
at nonnegative times. Values at discontinuities need not equal either limit. -/
def PiecewiseContinuousOnNonneg (r : ℝ → ℝ) : Prop :=
  (∀ T : ℝ, 0 < T → ∃ s : Set ℝ, s.Finite ∧ ContinuousOn r (Icc 0 T \ s)) ∧
    (∀ t : ℝ, 0 < t → ∃ l : ℝ, Tendsto r (𝓝[<] t) (𝓝 l)) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ l : ℝ, Tendsto r (𝓝[>] t) (𝓝 l))

/-- The scalar model-reference adaptive feedback `u = -θhat * x - a_m * x + r`: given the
model rate `a_m`, the reference `r`, the plant state `x` and the parameter estimate `θhat`,
the input applied at time `t` is `-θhat t * x t - a_m * x t + r t`. -/
def scalarMRACControl (a_m : ℝ) (r x θhat : ℝ → ℝ) (t : ℝ) : ℝ :=
  -θhat t * x t - a_m * x t + r t

/-- A Carathéodory solution of the plant, reference model and adaptation law with the
specified initial values `x₀`, `xm₀` and `θhat₀`. For every `t` with `0 ≤ t`, the
trajectories `x`, `xm` and `θhat` are absolutely continuous on `[0, t]`, the three
right-hand sides `θ * x + u`, `-a_m * xm + r` and `γ * x * (x - xm)` are interval integrable
on `[0, t]`, and the integral equations `x t = x₀ + ∫ s in (0 : ℝ)..t, θ * x s + u s`,
`xm t = xm₀ + ∫ s in (0 : ℝ)..t, -a_m * xm s + r s` and
`θhat t = θhat₀ + ∫ s in (0 : ℝ)..t, γ * x s * (x s - xm s)` hold, where `u` is
`scalarMRACControl a_m r x θhat`. Regularity and integrability are local to nonnegative
times. -/
def IsScalarMRACSolution (θ a_m γ : ℝ) (r : ℝ → ℝ) (x₀ xm₀ θhat₀ : ℝ)
    (x xm θhat : ℝ → ℝ) : Prop :=
  let u := scalarMRACControl a_m r x θhat
  ∀ t : ℝ, 0 ≤ t →
    AbsolutelyContinuousOnInterval x 0 t ∧
    AbsolutelyContinuousOnInterval xm 0 t ∧
    AbsolutelyContinuousOnInterval θhat 0 t ∧
    IntervalIntegrable (fun s => θ * x s + u s) volume 0 t ∧
    IntervalIntegrable (fun s => -a_m * xm s + r s) volume 0 t ∧
    IntervalIntegrable (fun s => γ * x s * (x s - xm s)) volume 0 t ∧
    x t = x₀ + ∫ s in (0 : ℝ)..t, θ * x s + u s ∧
    xm t = xm₀ + ∫ s in (0 : ℝ)..t, -a_m * xm s + r s ∧
    θhat t = θhat₀ + ∫ s in (0 : ℝ)..t, γ * x s * (x s - xm s)

/-- **Scalar model-reference adaptive tracking.** For any constant plant parameter `θ`,
positive model rate `a_m` and adaptation gain `γ`, and bounded piecewise-continuous
reference `r`, every initial triple admits a unique solution on `[0, ∞)`. The plant state,
model state, parameter estimate and control stay bounded, and the tracking error tends
to zero.

The differential equations are read in the integral (Carathéodory) sense: trajectories are
locally absolutely continuous and satisfy the integral equations from zero on each `[0, t]`;
equivalently, the equations hold almost everywhere. No everywhere-differentiable solution is
required, so jumps in the reference are allowed: if `r` jumps from `0` to `1` at time `1`
and `xm₀ = 0`, the model trajectory has left derivative `0` and right derivative `1` at
`t = 1`. Uniqueness concerns only nonnegative times. No convergence of the parameter
estimate to `θ` is asserted.

This is the bounded piecewise-continuous instance of
`ControlTheory.scalar_model_reference_adaptive_tracking`, which asks for the same bounds,
half-line uniqueness and error limit for the larger class of bounded locally integrable
references; every bounded piecewise-continuous reference qualifies, and the model equations
agree by `MathlibExt.Analysis.ODE.Caratheodory.isSolution_iff_integral`.

Source: ATLAS, *Scalar model-reference adaptive tracking*,
https://github.com/facebookresearch/atlas-lean. The page derives the adaptive law and
Lyapunov identity and uses B. Farkas and S.-A. Wegner, *Variations on Barbălat's lemma*,
American Mathematical Monthly 123(8) (2016), Theorem 1, https://arxiv.org/abs/1411.1611.
The proved prerequisites are imported from `MathlibExt.Analysis.Control.Barbalat` and
`MathlibExt.Analysis.ODE.MaximalSolution`. -/
theorem_wanted scalar_model_reference_adaptive_tracking
    (θ a_m γ : ℝ) (ha_m : 0 < a_m) (hγ : 0 < γ) (r : ℝ → ℝ)
    (hr : PiecewiseContinuousOnNonneg r)
    (hr_bounded : ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → |r t| ≤ R)
    (x₀ xm₀ θhat₀ : ℝ) :
    ∃ x xm θhat : ℝ → ℝ,
      IsScalarMRACSolution θ a_m γ r x₀ xm₀ θhat₀ x xm θhat ∧
      (∀ x' xm' θhat' : ℝ → ℝ,
        IsScalarMRACSolution θ a_m γ r x₀ xm₀ θhat₀ x' xm' θhat' →
          EqOn x' x (Ici 0) ∧ EqOn xm' xm (Ici 0) ∧ EqOn θhat' θhat (Ici 0)) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        |x t| ≤ C ∧ |xm t| ≤ C ∧ |θhat t| ≤ C ∧
          |scalarMRACControl a_m r x θhat t| ≤ C) ∧
      Tendsto (fun t => x t - xm t) atTop (𝓝 0)

end WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted
