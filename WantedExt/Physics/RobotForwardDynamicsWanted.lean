/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.Analysis.ODE.MaximalSolution

/-! # Robot forward dynamics as a control-affine state-space system -/

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise Topology

namespace WantedExt.Physics

/-- Let an `n`-joint robot have equations of motion
`τ = M(θ) θ'' + h(θ, θ')`, with a continuously differentiable mass matrix `M` that is
symmetric positive definite everywhere and a continuously differentiable lumped force `h`.
Configurations are `Fin n → ℝ`, and states are pairs `(θ, ω)`.

1. For a twice-differentiable configuration curve on an open time interval, the equations of
   motion hold exactly when its state `(θ, θ')` solves `x' = f(x) + G(x)τ`, where
   `f(θ, ω) = (ω, -M(θ)⁻¹ h(θ, ω))` and `G(θ, ω)u = (0, M(θ)⁻¹ u)`.
2. Both `f` and the continuous-linear-map-valued `G` are continuously differentiable and
   locally Lipschitz. Every initial state and piecewise-continuous torque signal has a unique
   maximal solution. Every locally Lipschitz feedback gives a locally Lipschitz closed loop.
3. For constant torque `τ₀`, an equilibrium is exactly a state `(θ, 0)` with `h(θ, 0) = τ₀`.
   If `h(θ, 0) = g(θ)`, holding a configuration at rest requires exactly its gravity torque.

Here piecewise continuity means continuity outside a breakpoint set meeting each compact
interval in finitely many points, with finite left and right limits at every breakpoint.
Solutions satisfy the integral equation and are continuous across torque jumps; the classical
ODE holds wherever the torque is continuous. Maximality and uniqueness concern the interval
and the restriction of the curve to it, rather than its arbitrary values outside the interval.
The continuous-input existence prerequisite is `ode_maximal_solution_exit_compact`.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press (2017), Chapter 8, equations (8.1)–(8.2), p. 271;
preprint at http://modernrobotics.org. The state-space, regularity, and equilibrium conclusions
are the derived forward-dynamics result. -/
public theorem_wanted robot_forward_dynamics_control_affine {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (hM : ContDiff ℝ 1 M) (hM_pos : ∀ θ, (M θ).PosDef) (hh : ContDiff ℝ 1 h) :
    let Q := Fin n → ℝ
    let X := Q × Q
    let f : X → X := fun x => (x.2, -((M x.1)⁻¹ *ᵥ h x))
    let G : X → Q →L[ℝ] X := fun x =>
      (0 : Q →L[ℝ] Q).prod (Matrix.toLin' (M x.1)⁻¹).toContinuousLinearMap
    let piecewiseContinuous : (ℝ → Q) → Prop := fun τ =>
      ∃ B : Set ℝ, (∀ a b : ℝ, (B ∩ Icc a b).Finite) ∧ ContinuousOn τ Bᶜ ∧
        ∀ t ∈ B, ∃ l r : Q,
          Tendsto τ (𝓝[Iio t] t) (𝓝 l) ∧ Tendsto τ (𝓝[Ioi t] t) (𝓝 r)
    let solution : (ℝ → Q) → Set ℝ → (ℝ → X) → Prop := fun τ I x =>
      IsOpen I ∧ I.OrdConnected ∧ ContinuousOn x I ∧
        ∀ s ∈ I, ∀ t ∈ I,
          IntervalIntegrable (fun u => f (x u) + G (x u) (τ u)) volume s t ∧
          x t = x s + ∫ u in s..t, f (x u) + G (x u) (τ u)
    (∀ (I : Set ℝ), IsOpen I → ∀ (θ : ℝ → Q),
      DifferentiableOn ℝ θ I → DifferentiableOn ℝ (deriv θ) I → ∀ (τ : ℝ → Q),
        (∀ t ∈ I, τ t = M (θ t) *ᵥ deriv (deriv θ) t + h (θ t, deriv θ t)) ↔
        ∀ t ∈ I, HasDerivAt (fun u => (θ u, deriv θ u))
          (f (θ t, deriv θ t) + G (θ t, deriv θ t) (τ t)) t) ∧
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 G ∧ LocallyLipschitz f ∧ LocallyLipschitz G ∧
    (∀ (τ : ℝ → Q), piecewiseContinuous τ → ∀ (t₀ : ℝ) (x₀ : X),
      ∃ (I : Set ℝ) (x : ℝ → X), solution τ I x ∧ t₀ ∈ I ∧ x t₀ = x₀ ∧
        (∀ (J : Set ℝ) (y : ℝ → X), solution τ J y → t₀ ∈ J → y t₀ = x₀ →
          J ⊆ I ∧ EqOn y x J)) ∧
    (∀ (τ : ℝ → Q) (I : Set ℝ) (x : ℝ → X), solution τ I x →
      ∀ t ∈ I, ContinuousAt τ t → HasDerivAt x (f (x t) + G (x t) (τ t)) t) ∧
    (∀ k : X → Q, LocallyLipschitz k →
      LocallyLipschitz (fun x => f x + G x (k x))) ∧
    (∀ (τ₀ : Q) (x : X), f x + G x τ₀ = 0 ↔ x.2 = 0 ∧ h (x.1, 0) = τ₀) ∧
    ∀ (g : Q → Q), (∀ θ : Q, h (θ, 0) = g θ) → ∀ (θ : Q) (τ₀ : Q),
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (θ, (0 : Q)))
        (f (θ, 0) + G (θ, 0) τ₀) t) ↔ τ₀ = g θ

end WantedExt.Physics
