/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.SelkovUnboundedOscillationsWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Michaelis–Menten Selkov system

The Michaelis–Menten Selkov system is the quasi-steady-state reduction of Selkov's glycolytic
oscillator, with parameters `α, β > 0`, a cooperativity exponent `γ > 1` and `0 < ν < 1`:

  `x' = 1 - x y^γ / (1 + ν y^γ (β + x))`,  `y' = α (x y^γ / (1 + ν y^γ (β + x)) - y)`.

The basic Selkov system of `WantedExt.Biology.SelkovUnboundedOscillationsWanted` is its limit
`ν = 0`. This module states the late-time asymptotics of its escaping solutions and its global
properties: the positive steady state and its stability, the Hopf bifurcation, and the escape
asymptotics near infinity and for one parameter choice at `γ = 2`.

The source leaves open whether solutions with unbounded oscillations exist for `ν > 0`; that
question is not stated here.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", Journal of
Mathematical Biology 82 (2021), 11, https://doi.org/10.1007/s00285-021-01560-y: Equations (7)–(8),
Theorem 3 and Theorem 4, with Lemmas 5–9.
-/

@[expose] public section

namespace WantedExt.Biology.MichaelisMentenSelkovWanted

open Filter Set
open scoped Topology
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics
open WantedExt.Biology.SelkovUnboundedOscillationsWanted (Positive)

/-- The Michaelis–Menten reaction rate `x y^γ / (1 + ν y^γ (β + x))` at the point `(x, y)` with
real powers, meant for `y > 0`. With `ν = 0` it is the mass-action rate `x y^γ`.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Equations (7)–(8). -/
noncomputable def reactionRate (β γ ν : ℝ) (p : Plane) : ℝ :=
  p 0 * Real.rpow (p 1) γ / (1 + ν * Real.rpow (p 1) γ * (β + p 0))

/-- The vector field `(x, y) ↦ (1 - r, α (r - y))` of the Michaelis–Menten Selkov system, where
`r = reactionRate β γ ν (x, y)`.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Equations (7)–(8). -/
noncomputable def mmField (α β γ ν : ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 ![1 - reactionRate β γ ν p, α * (reactionRate β γ ν p - p 1)]

/-- The point `((1 + β ν) / (1 - ν), 1)`, the candidate positive steady state of the system.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 4. -/
noncomputable def steadyState (β ν : ℝ) : Plane :=
  WithLp.toLp 2 ![(1 + β * ν) / (1 - ν), 1]

/-- The Jacobian matrix of `mmField α β γ ν` at `steadyState β ν`, with rows for `x'` and `y'` and
columns for `x` and `y`: `-(1 - ν)² / (1 + β ν)`, `-γ (1 - ν) / (1 + β ν)` and
`α (1 - ν)² / (1 + β ν)`, `α (γ (1 - ν) / (1 + β ν) - 1)`. Its determinant is
`α (1 - ν)² / (1 + β ν)`.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 4, the matrix `J`. -/
noncomputable def jacobian (α β γ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 - ν) ^ 2 / (1 + β * ν), -γ * (1 - ν) / (1 + β * ν);
    α * (1 - ν) ^ 2 / (1 + β * ν), α * (γ * (1 - ν) / (1 + β * ν) - 1)]

/-- `z` is a solution on `[a, ∞)` that stays in the open positive quadrant: it is an integral
curve of `mmField α β γ ν` there.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 2, Equations (7)–(8); every
solution with positive initial data stays positive on its interval of existence and exists for all
forward times. -/
def IsSolutionFrom (α β γ ν : ℝ) (a : ℝ) (z : ℝ → Plane) : Prop :=
  IsIntegralCurveOn z (fun _ p => mmField α β γ ν p) (Ici a) ∧ ∀ t ∈ Ici a, Positive (z t)

/-- A solution defined and positive for all forward times from `0`: `IsSolutionFrom` at `a = 0`.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 2. -/
def IsForwardSolution (α β γ ν : ℝ) (z : ℝ → Plane) : Prop :=
  IsSolutionFrom α β γ ν 0 z

/-- A nonconstant positive periodic solution defined for all times, with a strictly positive
period.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 4. -/
def IsPeriodicSolution (α β γ ν : ℝ) (z : ℝ → Plane) : Prop :=
  IsIntegralCurve z (fun _ p => mmField α β γ ν p) ∧ (∀ t, Positive (z t)) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) ∧ ∃ s t : ℝ, z s ≠ z t

/-- Lyapunov stability of the set `K` (an orbit or a point) for forward solutions, as a set: every
forward solution that starts within some `δ` of `K` stays within `ε` of `K` for all forward
times.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 4. -/
def IsOrbitallyStable (α β γ ν : ℝ) (K : Set Plane) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → Plane, IsForwardSolution α β γ ν z →
    Metric.infDist (z 0) K < δ → ∀ t ∈ Ici (0 : ℝ), Metric.infDist (z t) K < ε

/-- Asymptotic stability of the set `K` for forward solutions: Lyapunov stability together with
convergence of the distance to `K` to zero for forward solutions that start near `K`.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 4. -/
def IsOrbitallyAsymptoticallyStable (α β γ ν : ℝ) (K : Set Plane) : Prop :=
  IsOrbitallyStable α β γ ν K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → Plane,
    IsForwardSolution α β γ ν z → Metric.infDist (z 0) K < δ →
      Tendsto (fun t => Metric.infDist (z t) K) atTop (𝓝 0)

/-- The escape asymptotics `x(τ) = τ (1 + o(1))` and `y(τ) = y₁ e^{-α τ} (1 + o(1))` for a
constant `y₁`, written with ratios: `x(τ) / τ → 1` and `y(τ) / (y₁ e^{-α τ}) → 1`, which forces
`y₁ ≠ 0`.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Theorem 3. -/
def HasEscapeAsymptotics (α : ℝ) (z : ℝ → Plane) : Prop :=
  Tendsto (fun t => z t 0 / t) atTop (𝓝 1) ∧
    ∃ y₁ : ℝ, Tendsto (fun t => z t 1 / (y₁ * Real.exp (-α * t))) atTop (𝓝 1)

/-- The slow escape asymptotics `x(τ) = τ (1 + o(1))` and `y(τ) = τ^{-1/(γ-1)} (1 + o(1))`,
written with ratios: `x(τ) / τ → 1` and `y(τ) τ^{1/(γ-1)} → 1`.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", J. Math.
Biol. 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Theorem 3. -/
def HasSlowEscapeAsymptotics (γ : ℝ) (z : ℝ → Plane) : Prop :=
  Tendsto (fun t => z t 0 / t) atTop (𝓝 1) ∧
    Tendsto (fun t => z t 1 * Real.rpow t (1 / (γ - 1))) atTop (𝓝 1)

/-- **Escape asymptotics of the Michaelis–Menten Selkov system.** Let `γ > 1`, `α, β > 0` and
`0 < ν < 1`. There is `ε > 0` such that every forward solution with `x(0) > 1/ε` and
`x(0) y(0)^γ < ε` has the asymptotics `x(τ) = τ (1 + o(1))` and
`y(τ) = y₁ e^{-α τ} (1 + o(1))` for some constant `y₁`. There is also a solution, unique up to time
translation, with `x(τ) = τ (1 + o(1))` and `y(τ) = τ^{-1/(γ-1)} (1 + o(1))`: it is positive on
some `[a, ∞)`, has these asymptotics, and every other positive solution on some `[b, ∞)` with
these asymptotics is a time translate of it where both are defined. The leading-order asymptotics
do not depend on `ν`. The number `ε` depends on the parameters.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", Journal of
Mathematical Biology 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Theorem 3. -/
theorem_wanted mmSelkov_escape_asymptotics (α β γ ν : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ → Plane, IsForwardSolution α β γ ν z →
      ε⁻¹ < z 0 0 → z 0 0 * Real.rpow (z 0 1) γ < ε → HasEscapeAsymptotics α z) ∧
    ∃ (a : ℝ) (z : ℝ → Plane), IsSolutionFrom α β γ ν a z ∧ HasSlowEscapeAsymptotics γ z ∧
      ∀ (b : ℝ) (w : ℝ → Plane), IsSolutionFrom α β γ ν b w → HasSlowEscapeAsymptotics γ w →
        ∃ c : ℝ, ∀ t : ℝ, b ≤ t → a ≤ t + c → w t = z (t + c)

/-- **Global properties of the Michaelis–Menten Selkov system.** Let `γ > 1`, `α, β > 0` and
`0 < ν < 1`, and write `P₀ = ((1 + β ν) / (1 - ν), 1)` and, when `γ (1 - ν) > 1 + β ν`,
`α₀ = (1 - ν)² / (γ (1 - ν) - (1 + β ν))`.
1. `P₀` is the unique positive steady state.
2. If `γ (1 - ν) ≤ 1 + β ν`, then `P₀` is asymptotically stable. Otherwise `P₀` is asymptotically
   stable for `α < α₀` and not stable for `α > α₀`.
3. At `α = α₀` (when `γ (1 - ν) > 1 + β ν`) a Hopf bifurcation occurs in the sense that the
   Jacobian of the field at `P₀` is `jacobian α β γ ν`, its trace vanishes and its determinant is
   positive at `α₀` (a pair of purely imaginary eigenvalues), and the derivative with respect to
   `α` of its trace, twice the derivative of the real part of the eigenvalues, is nonzero. That
   the bifurcation can be subcritical or supercritical for suitable parameters is stated by
   `mmSelkov_hopf_criticality`.
4. For all `(α, ν)` there are `x₀, y₀ > 0` such that any forward solution with `x ≥ x₀` and
   `y ≤ y₀` at some time `t₀ ≥ 0` has the escape asymptotics of `mmSelkov_escape_asymptotics`.
5. For `γ = 2` and every `β > 0` there are positive `(α, ν)`, with `ν < 1`, such that every forward
   solution other than the steady state has these escape asymptotics.

The source computes the eigenvalues in item 3 and calls the crossing of the imaginary axis a
Hopf bifurcation; whether periodic solutions occur, and on which side, depends on the sign of the
Lyapunov number, which `mmSelkov_hopf_criticality` addresses. The source contrasts the unstable
periodic solutions with the basic Selkov system (`ν = 0`), where it recalls from Brechmann and
Rendall (2018) that every periodic solution is asymptotically stable; that statement is not made
here. The proof of item 5 in the source is a
sketch that refers to the mass-action case, and its case distinction for the centre manifolds
is partly left open. The source does not prove the existence of unbounded oscillations for
`ν > 0`.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", Journal of
Mathematical Biology 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 4 and
Theorem 4. -/
theorem_wanted mmSelkov_global_properties (β γ ν : ℝ) (hβ : 0 < β) (hγ : 1 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    (Positive (steadyState β ν) ∧ ∀ α : ℝ, 0 < α → ∀ p : Plane, Positive p →
      (mmField α β γ ν p = 0 ↔ p = steadyState β ν)) ∧
    (∀ α : ℝ, 0 < α →
      (γ * (1 - ν) ≤ 1 + β * ν →
        IsOrbitallyAsymptoticallyStable α β γ ν {steadyState β ν}) ∧
      (1 + β * ν < γ * (1 - ν) →
        (α < (1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν)) →
          IsOrbitallyAsymptoticallyStable α β γ ν {steadyState β ν}) ∧
        ((1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν)) < α →
          ¬ IsOrbitallyStable α β γ ν {steadyState β ν}))) ∧
    (1 + β * ν < γ * (1 - ν) →
      (∀ α : ℝ, 0 < α → HasFDerivAt (mmField α β γ ν)
        (Matrix.toEuclideanLin (jacobian α β γ ν)).toContinuousLinearMap (steadyState β ν)) ∧
      (jacobian ((1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν))) β γ ν).trace = 0 ∧
      0 < (jacobian ((1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν))) β γ ν).det ∧
      deriv (fun α => (jacobian α β γ ν).trace)
        ((1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν))) ≠ 0) ∧
    (∀ α : ℝ, 0 < α → ∃ x₀ y₀ : ℝ, 0 < x₀ ∧ 0 < y₀ ∧ ∀ z : ℝ → Plane,
      IsForwardSolution α β γ ν z → ∀ t₀ : ℝ, 0 ≤ t₀ → x₀ ≤ z t₀ 0 → z t₀ 1 ≤ y₀ →
        HasEscapeAsymptotics α z) ∧
    (γ = 2 → ∃ α ν' : ℝ, 0 < α ∧ 0 < ν' ∧ ν' < 1 ∧ ∀ z : ℝ → Plane,
      IsForwardSolution α β γ ν' z → z 0 ≠ steadyState β ν' → HasEscapeAsymptotics α z)

/-- **Subcritical and supercritical Hopf bifurcations of the Michaelis–Menten Selkov system.** There
are parameters `β > 0`, `γ > 1` and `0 < ν < 1` with `γ (1 - ν) > 1 + β ν` for which the Hopf
bifurcation at `α₀ = (1 - ν)² / (γ (1 - ν) - (1 + β ν))` is subcritical: for all `α` in some
interval below `α₀` there is an unstable periodic solution, one whose orbit is not Lyapunov
stable. There are also such parameters for which it is supercritical: for all `α` in some interval
above `α₀` there is a periodic solution whose orbit is asymptotically stable.

The source proves the existence of parameters with a positive Lyapunov number for `γ = 2`, `β`
small and `ν` near `1/2`, and negative for `ν` small; it takes the conclusions on the periodic
solutions from the standard Hopf bifurcation theorem. The source does not prove that the periodic
solutions lie near the steady state or that they are unique, and the periodic solutions here are
not claimed to be.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis", Journal of
Mathematical Biology 82 (2021), https://doi.org/10.1007/s00285-021-01560-y; Section 4 and
Theorem 4. -/
theorem_wanted mmSelkov_hopf_criticality :
    (∃ β γ ν : ℝ, 0 < β ∧ 1 < γ ∧ 0 < ν ∧ ν < 1 ∧ 1 + β * ν < γ * (1 - ν) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ,
        (1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν)) - δ < α →
        α < (1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν)) →
          ∃ z : ℝ → Plane, IsPeriodicSolution α β γ ν z ∧
            ¬ IsOrbitallyStable α β γ ν (range z)) ∧
    (∃ β γ ν : ℝ, 0 < β ∧ 1 < γ ∧ 0 < ν ∧ ν < 1 ∧ 1 + β * ν < γ * (1 - ν) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ,
        (1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν)) < α →
        α < (1 - ν) ^ 2 / (γ * (1 - ν) - (1 + β * ν)) + δ →
          ∃ z : ℝ → Plane, IsPeriodicSolution α β γ ν z ∧
            IsOrbitallyAsymptoticallyStable α β γ ν (range z))

end WantedExt.Biology.MichaelisMentenSelkovWanted
