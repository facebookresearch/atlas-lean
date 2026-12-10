/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Input-to-state stability and ISS-Lyapunov characterization -/

@[expose] public section

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff Interval

namespace WantedExt.Physics

noncomputable section

/-- Comparison function of class `K`: continuous and strictly increasing on `[0, ∞)` with
`α 0 = 0`, mapping `[0, ∞)` into itself. -/
public def IsClassK (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Ici 0) ∧ StrictMonoOn α (Ici 0) ∧ α 0 = 0 ∧ ∀ r ∈ Ici 0, 0 ≤ α r

/-- Comparison function of class `K∞`: class `K` with `α r → ∞` as `r → ∞`. -/
public def IsClassKInf (α : ℝ → ℝ) : Prop :=
  IsClassK α ∧ Tendsto α atTop atTop

/-- Comparison function of class `KL`: `β (·, t)` is class `K` for each fixed `t ≥ 0`, and for
each fixed `r ≥ 0`, `β r t` is nonincreasing in `t` and tends to `0` as `t → ∞`. -/
public def IsClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici 0, IsClassK (fun r => β r t)) ∧
  (∀ r ∈ Ici 0, Tendsto (fun t => β r t) atTop (nhds 0)) ∧
  (∀ r ∈ Ici 0, AntitoneOn (fun t => β r t) (Ici 0))

/-- Carathéodory solution of `ẋ = f (x, d)` on `[0, ∞)` from `x0`: `x` is continuous on
`[0, ∞)` with `x 0 = x0`, the map `s ↦ f (x s, d s)` is integrable on every `(0, T]`, `x`
satisfies the integral equation `x t = x0 + ∫ s in 0..t, f (x s, d s)` for all `t ≥ 0`, and
the ODE holds almost everywhere. The integral equation rules out singular (Cantor-type)
fake solutions that satisfy the ODE only almost everywhere. -/
public def IsCaratheodorySolution {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x0 : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x0 ∧ ContinuousOn x (Ici 0) ∧
  (∀ T ∈ Ici (0 : ℝ), IntegrableOn (fun s => f (x s, d s)) (Ioc 0 T) volume) ∧
  (∀ t ∈ Ici (0 : ℝ), x t = x0 + ∫ s in (0 : ℝ)..t, f (x s, d s)) ∧
  (∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt x (f (x t, d t)) t)

/-- Input-to-state stability of `ẋ = f (x, d)` with `L∞` disturbances on `[0, ∞)`: there are
`β ∈ KL` and `γ ∈ K` such that for every initial state and every essentially bounded
measurable disturbance, a global Carathéodory solution exists and every such solution
satisfies `‖x t‖ ≤ β ‖x0‖ t + γ ‖d‖∞` for all `t ≥ 0`, where `‖d‖∞` is the essential
supremum on `[0, ∞)`. -/
public def IsInputToStateStable {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ β γ, IsClassKL β ∧ IsClassK γ ∧
    ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ d : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp d ⊤ (volume.restrict (Ici 0)) →
      (∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodorySolution f x0 d x) ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodorySolution f x0 d x →
        ∀ t ∈ Ici 0,
          ‖x t‖ ≤ β ‖x0‖ t + γ (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal

/-- Smooth ISS-Lyapunov function (implication form): `V` is `C^∞` and nonnegative, sandwiched
between two `K∞` functions of `‖x‖`, with `⟪∇V x, f (x, d)⟫ ≤ -α3 ‖x‖` whenever
`‖x‖ ≥ χ ‖d‖`. -/
public def IsISSLyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧
  ∃ α1 α2 α3 χ : ℝ → ℝ,
    IsClassKInf α1 ∧ IsClassKInf α2 ∧ IsClassKInf α3 ∧ IsClassK χ ∧
    (∀ x, α1 ‖x‖ ≤ V x ∧ V x ≤ α2 ‖x‖) ∧
    ∀ x d, χ ‖d‖ ≤ ‖x‖ → ⟪gradient V x, f (x, d)⟫_ℝ ≤ -α3 ‖x‖

/-- Smooth ISS-Lyapunov function (dissipation form): as in `IsISSLyapunov`, but with
`⟪∇V x, f (x, d)⟫ ≤ -α3 ‖x‖ + σ ‖d‖` for all `x` and `d`. -/
public def IsISSLyapunovDiss {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧
  ∃ α1 α2 α3 σ : ℝ → ℝ,
    IsClassKInf α1 ∧ IsClassKInf α2 ∧ IsClassKInf α3 ∧ IsClassK σ ∧
    (∀ x, α1 ‖x‖ ≤ V x ∧ V x ≤ α2 ‖x‖) ∧
    ∀ x d, ⟪gradient V x, f (x, d)⟫_ℝ ≤ -α3 ‖x‖ + σ ‖d‖

/-- A `C¹` system `ẋ = f (x, d)` with `f (0, 0) = 0` is input-to-state stable if and only if
it admits a smooth (`C^∞`) ISS-Lyapunov function in implication form; moreover the
implication and dissipation forms are equivalent for the same `V`. The `L∞` norm is the
essential supremum on `[0, ∞)`.

Source: E. D. Sontag and Y. Wang, On Characterizations of the Input-to-State Stability
Property, Systems & Control Letters 24(5) (1995), 351–359,
doi:10.1016/0167-6911(94)00050-6. -/
public theorem_wanted input_to_state_stable_iff_iss_lyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (hf : ContDiff ℝ 1 f) (hf0 : f (0, 0) = 0) :
    (IsInputToStateStable f ↔ ∃ V, IsISSLyapunov f V) ∧
    ∀ V, IsISSLyapunov f V ↔ IsISSLyapunovDiss f V

end

end WantedExt.Physics
