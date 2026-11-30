/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Equilibria of monotone input/output systems under positive feedback

For a monotone single-input single-output system with a positivity cone, a state space that is
the closure of its interior, a `C¹` vector field and output map, and unique forward solutions
in the state space for each admissible input, suppose that the system has a non-degenerate
input-to-state characteristic `kX` and that all outputs in the state space are admissible inputs.
Under unitary positive feedback, `kX` maps fixed points of the input/output characteristic
bijectively to the closed-loop equilibria.

## References

* David Angeli and Eduardo D. Sontag, *Multi-stability in monotone input/output systems*,
  Systems & Control Letters 51 (2004), 185–202. Theorem 3 (first part), with proof in §7.
  https://www.sontaglab.org/FTPDIR/angeli_sontag_multistability_SCL04.pdf
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted

open MeasureTheory Filter Topology

variable {n : ℕ}

/-- A positivity cone in `ℝ^n`: a nonempty closed convex cone (closed under nonnegative scaling),
pointed (`K ∩ -K = {0}`), with nonempty interior. -/
structure IsPositivityCone (K : Set (Fin n → ℝ)) : Prop where
  nonempty : K.Nonempty
  closed : IsClosed K
  convex : Convex ℝ K
  smul_mem : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K
  pointed : ∀ x, x ∈ K → -x ∈ K → x = 0
  interior_nonempty : (interior K).Nonempty

/-- An input: a measurable function `u : ℝ → ℝ`, bounded on `[0, T]` for every `T`, with values in
`U` on `[0, ∞)`. -/
def IsInput (U : Set ℝ) (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ (∀ T, ∃ M, ∀ t ∈ Set.Icc 0 T, |u t| ≤ M) ∧ ∀ t, 0 ≤ t → u t ∈ U

/-- `x` is a solution of `ẋ = g(x, t)` on `[0, ∞)` from `ξ`, in integral form:
`x t = ξ + ∫₀ᵗ g (x s) s ds` for all `t ≥ 0`, with `x` continuous. -/
def IsSolution (g : (Fin n → ℝ) → ℝ → Fin n → ℝ) (ξ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  Continuous x ∧ ∀ t, 0 ≤ t → x t = ξ + ∫ s in (0 : ℝ)..t, g (x s) s

/-- The jacobian `D_x f(x, u)` of `f` with respect to the state. -/
noncomputable def stateJacobian (f : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x : Fin n → ℝ) (u : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fun z => f z u) x (Pi.single j 1) i

/-- A single-input single-output system `ẋ = f(x, u)`, `y = h(x)` with state space `X`, input set
`U`, positivity cone `K` on states and solution map `φ t ξ u`. As the source assumes, `X` is the
closure of an open set, and for every `ξ ∈ X` and every input `u` the solution `t ↦ φ t ξ u`
exists on `[0, ∞)`, stays in `X`, and is the unique solution with these properties. The vector
field `f` (jointly in `(x, u)`) and the output map `h` are continuously differentiable (`C¹`):
the source takes `f` differentiable for simplicity and `h` monotone, and this encoding takes `C¹`
for the linearization of the closed loop and the generic convergence argument. -/
structure IOSystem (n : ℕ) where
  /-- The positivity cone ordering the states. -/
  K : Set (Fin n → ℝ)
  /-- The state space. -/
  X : Set (Fin n → ℝ)
  /-- The input set. -/
  U : Set ℝ
  /-- The vector field. -/
  f : (Fin n → ℝ) → ℝ → Fin n → ℝ
  /-- The output map. -/
  h : (Fin n → ℝ) → ℝ
  /-- The solution map `φ t ξ u`. -/
  φ : ℝ → (Fin n → ℝ) → (ℝ → ℝ) → Fin n → ℝ
  cone : IsPositivityCone K
  closure_interior : closure (interior X) = X
  contDiff_f : ContDiff ℝ 1 (Function.uncurry f)
  contDiff_h : ContDiff ℝ 1 h
  solution : ∀ ξ ∈ X, ∀ u, IsInput U u →
    IsSolution (fun x t => f x (u t)) ξ (fun t => φ t ξ u) ∧ ∀ t, 0 ≤ t → φ t ξ u ∈ X
  unique : ∀ ξ ∈ X, ∀ u, IsInput U u → ∀ x : ℝ → Fin n → ℝ,
    IsSolution (fun x t => f x (u t)) ξ x → (∀ t, 0 ≤ t → x t ∈ X) →
      ∀ t, 0 ≤ t → x t = φ t ξ u

namespace IOSystem

variable (sys : IOSystem n)

/-- The system is monotone: for `ξ₁, ξ₂ ∈ X` and inputs `u₁`, `u₂` (`IsInput U`), `ξ₁ - ξ₂ ∈ K`
and `u₁ ≥ u₂` on `[0, ∞)` imply `φ t ξ₁ u₁ - φ t ξ₂ u₂ ∈ K` for all `t ≥ 0`; and the output map
is monotone on `X`. -/
def IsMonotone : Prop :=
  (∀ ξ₁ ∈ sys.X, ∀ ξ₂ ∈ sys.X, ∀ u₁ u₂, IsInput sys.U u₁ → IsInput sys.U u₂ →
    ξ₁ - ξ₂ ∈ sys.K → (∀ t, 0 ≤ t → u₂ t ≤ u₁ t) →
      ∀ t, 0 ≤ t → sys.φ t ξ₁ u₁ - sys.φ t ξ₂ u₂ ∈ sys.K) ∧
  ∀ x₁ ∈ sys.X, ∀ x₂ ∈ sys.X, x₁ - x₂ ∈ sys.K → sys.h x₂ ≤ sys.h x₁

/-- `kX` is a non-degenerate input-to-state characteristic: for every `u ∈ U`, `kX u ∈ X` is an
equilibrium of `ẋ = f(x, u)` that is Lyapunov stable and attracts every solution from `X` (so it
is the unique globally asymptotically stable equilibrium on `X`), and
`det D_x f(kX u, u) ≠ 0`. -/
def IsNondegenerateCharacteristic (kX : ℝ → Fin n → ℝ) : Prop :=
  ∀ u ∈ sys.U, kX u ∈ sys.X ∧ sys.f (kX u) u = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ ξ ∈ sys.X, dist ξ (kX u) < δ →
      ∀ t, 0 ≤ t → dist (sys.φ t ξ (fun _ => u)) (kX u) < ε) ∧
    (∀ ξ ∈ sys.X, Tendsto (fun t => sys.φ t ξ (fun _ => u)) atTop (𝓝 (kX u))) ∧
    (stateJacobian sys.f (kX u) u).det ≠ 0

end IOSystem

/-- **Equilibria of the positive feedback loop** (Angeli–Sontag 2004, Theorem 3, first part). Let
`sys` be a single-input single-output system (positivity cone `K`, state space `X` equal to the
closure of its interior, `C¹` vector field `f` and output map `h`, and a solution map `φ` giving,
for every `ξ ∈ X` and every input `u`, the unique solution from `ξ` on `[0, ∞)` that stays in `X`)
that is monotone, with a non-degenerate input-to-state characteristic `kX` on `U` (each constant
input `u ∈ U` has the unique globally asymptotically stable equilibrium `kX u ∈ X`, with
`det D_x f(kX u, u) ≠ 0`), and assume `h(X) ⊆ U`. Then `u ↦ kX u` is a bijection from the fixed
points `u ∈ U` of the input/output characteristic `kY = h ∘ kX` onto the equilibria `x ∈ X` of the
closed loop `ẋ = f(x, h(x))`.

Source: D. Angeli, E. D. Sontag, Systems Control Lett. 51 (2004) 185–202, Theorem 3
(arXiv:q-bio/0309002). -/
theorem bijOn_fixedPoints_equilibria (sys : IOSystem n) (hmono : sys.IsMonotone)
    {kX : ℝ → Fin n → ℝ} (hk : sys.IsNondegenerateCharacteristic kX)
    (hhU : ∀ x ∈ sys.X, sys.h x ∈ sys.U) :
    Set.BijOn kX {u | u ∈ sys.U ∧ sys.h (kX u) = u} {x | x ∈ sys.X ∧ sys.f x (sys.h x) = 0} := by
  -- Monotonicity is part of the source theorem but is not needed for the correspondence.
  have _ := hmono
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨hu, hfix⟩
    obtain ⟨hx, heq, _⟩ := hk u hu
    refine ⟨hx, ?_⟩
    rw [hfix]
    exact heq
  · rintro u ⟨_, hu⟩ v ⟨_, hv⟩ huv
    exact hu.symm.trans ((congrArg sys.h huv).trans hv)
  · rintro x ⟨hx, heq⟩
    have hu := hhU x hx
    have hInput : IsInput sys.U (fun _ => sys.h x) :=
      ⟨measurable_const, fun _ => ⟨|sys.h x|, fun _ _ => le_rfl⟩, fun _ _ => hu⟩
    have hSol : IsSolution (fun y _ => sys.f y (sys.h x)) x (fun _ => x) := by
      refine ⟨continuous_const, ?_⟩
      intro t _
      simp [heq]
    have hEq : (fun _ : ℝ => x) =ᶠ[atTop] (fun t => sys.φ t x (fun _ => sys.h x)) :=
      (eventually_ge_atTop 0).mono (sys.unique x hx _ hInput _ hSol (fun _ _ => hx))
    obtain ⟨_, _, _, hlim, _⟩ := hk (sys.h x) hu
    have hxk : x = kX (sys.h x) :=
      tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hlim x hx) hEq
    exact ⟨sys.h x, ⟨hu, congrArg sys.h hxk.symm⟩, hxk.symm⟩

end WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted
