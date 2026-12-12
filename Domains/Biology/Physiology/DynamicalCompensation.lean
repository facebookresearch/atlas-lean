/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Dynamical compensation of parametrized initialized systems

The predicate `WantedExt.Biology.DynamicalCompensationWanted.dynamicalCompensation` of
dynamical compensation (`P`-invariance) for a parametrized initialized family of input–output
systems, bundled with its defining characterization, together with the admissible inputs,
solutions, families and outputs it is stated with. The declarations keep the full names under
which they were stated with the wanted definition, so their pages stay linked.
-/

@[expose] public section

namespace WantedExt.Biology.DynamicalCompensationWanted

open Set Filter MeasureTheory
open scoped Topology

/-- Inputs take values in `U` at nonnegative times. On each bounded time interval they
are continuous outside a finite set, with finite right limits everywhere and finite left
limits at positive times. Values at jumps are unrestricted within `U`.
The extension to negative times is irrelevant. -/
def AdmissibleInput {m : ℕ} (U : Set (Fin m → ℝ)) (u : ℝ → Fin m → ℝ) : Prop :=
  MapsTo u (Ici 0) U ∧
    (∀ T : ℝ, 0 < T → ∃ D : Finset ℝ, ContinuousOn u (Icc 0 T \ (D : Set ℝ))) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ v : Fin m → ℝ, Tendsto u (𝓝[>] t) (𝓝 v)) ∧
    (∀ t : ℝ, 0 < t → ∃ v : Fin m → ℝ, Tendsto u (𝓝[<] t) (𝓝 v))

/-- `x` solves `ẋ = f(x, u(t), p)` from `x(0) = ξ` on `[0, ∞)` with values in `X`: `x` is continuous
on `[0, ∞)` and maps it into `X`, and for every `t ≥ 0` the map `τ ↦ f(x(τ), u(τ), p)` is interval
integrable on `[0, t]` and `x(t) = ξ + ∫₀ᵗ f(x(τ), u(τ), p) dτ`. In integral form, input jumps need
no derivative at the switching times. Local integrability is explicit to exclude the totalized value
of an undefined integral. Nothing is required at negative times. -/
def IsSolution {n m s : ℕ}
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin s → ℝ) → Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) (ξ : Fin n → ℝ) (p : Fin s → ℝ)
    (x : ℝ → Fin n → ℝ) : Prop :=
  x 0 = ξ ∧ MapsTo x (Ici 0) X ∧ ContinuousOn x (Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun τ => f (x τ) (u τ) p) volume 0 t ∧
        x t = ξ + ∫ τ in 0..t, f (x τ) (u τ) p

/-- A parametrized initialized family of input–output systems `ẋ = f(x, u, p)`, `y = h(x, u, p)`,
with states in `X ⊆ ℝⁿ`, input values in `U ⊆ ℝᵐ`, outputs in `Y ⊆ ℝ^q` and parameters in `P ⊆ ℝˢ`.
It requires `h(x, u, p) ∈ Y` whenever `x ∈ X`, `u ∈ U` and `p ∈ P`, and an initial state
`initialState p ∈ X` for each `p ∈ P`. For every admissible input `u`, every `ξ ∈ X` and every
`p ∈ P`, the flow `t ↦ φ(t, ξ, u, p) = flow u ξ p t` is a solution from `ξ` (`IsSolution`) and
agrees for `t ≥ 0` with every other such solution. No condition is imposed at negative times. -/
structure InitializedFamily (n m q s : ℕ) where
  /-- States. -/
  X : Set (Fin n → ℝ)
  /-- Input values. -/
  U : Set (Fin m → ℝ)
  /-- Output values. -/
  Y : Set (Fin q → ℝ)
  /-- Parameters. -/
  P : Set (Fin s → ℝ)
  /-- State dynamics. -/
  f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin s → ℝ) → Fin n → ℝ
  /-- Output map. -/
  h : (Fin n → ℝ) → (Fin m → ℝ) → (Fin s → ℝ) → Fin q → ℝ
  /-- Outputs belong to the declared output set. -/
  output_mem : ∀ x ∈ X, ∀ u ∈ U, ∀ p ∈ P, h x u p ∈ Y
  /-- Parameter-dependent initialization. -/
  initialState : (Fin s → ℝ) → Fin n → ℝ
  /-- Each admissible parameter initializes a state in `X`. -/
  initialState_mem : ∀ p ∈ P, initialState p ∈ X
  /-- The solution map, in the order input, initial state, parameter, time. -/
  flow : (ℝ → Fin m → ℝ) → (Fin n → ℝ) → (Fin s → ℝ) → ℝ → Fin n → ℝ
  /-- Global existence and uniqueness for every input, initial state, and parameter. -/
  flow_spec : ∀ u, AdmissibleInput U u → ∀ ξ ∈ X, ∀ p ∈ P,
    IsSolution X f u ξ p (flow u ξ p) ∧
      ∀ x, IsSolution X f u ξ p x → EqOn x (flow u ξ p) (Ici 0)

/-- The output `ψ(t,ξ,u,p) = h(φ(t,ξ,u,p),u(t),p)`. -/
def output {n m q s : ℕ} (S : InitializedFamily n m q s)
    (t : ℝ) (ξ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : Fin s → ℝ) : Fin q → ℝ :=
  S.h (S.flow u ξ p t) (u t) p

/-- Optional physiological initialization: zero input is admissible and each
parameter-dependent initial state is a zero-input equilibrium. -/
def HasZeroInputEquilibria {n m q s : ℕ} (S : InitializedFamily n m q s) : Prop :=
  (0 : Fin m → ℝ) ∈ S.U ∧ ∀ p ∈ S.P, S.f (S.initialState p) 0 p = 0

/-- **Dynamical compensation (`P`-invariance).** For a parametrized initialized
family with unique global solutions, this predicate holds exactly when every piecewise
continuous input produces the same output at every nonnegative time for every pair of
parameters, starting each system from its own parameter-dependent initial state.
Thus no input-output experiment distinguishes parameter values: the parameter is
structurally unidentifiable from these initialized input-output data.

The ODE uses its integral solution convention at input jumps. The additional physiological
condition `HasZeroInputEquilibria S` describes full adaptation before stimulation; it is
optional and does not change this definition.

Sources: O. Karin, A. Swisa, B. Glaser, Y. Dor and U. Alon,
"Dynamical compensation in physiological circuits", Molecular Systems Biology 12(11)
(2016), Results, "Definition of dynamical compensation",
https://doi.org/10.15252/msb.20167216;
E. D. Sontag, "Dynamic compensation, parameter identifiability, and equivariances",
PLOS Computational Biology 13(4) (2017), e1005447, "Systems and equivalence",
Equations (1)-(4) and the zero-input steady-state remark,
https://doi.org/10.1371/journal.pcbi.1005447. -/
def dynamicalCompensation {n m q s : ℕ} (S : InitializedFamily n m q s) :
    { invariant : Prop // invariant ↔
      ∀ u : ℝ → Fin m → ℝ, AdmissibleInput S.U u →
        ∀ p ∈ S.P, ∀ r ∈ S.P, ∀ t : ℝ, 0 ≤ t →
          output S t (S.initialState p) u p = output S t (S.initialState r) u r } :=
  ⟨∀ u : ℝ → Fin m → ℝ, AdmissibleInput S.U u →
      ∀ p ∈ S.P, ∀ r ∈ S.P, ∀ t : ℝ, 0 ≤ t →
        output S t (S.initialState p) u p = output S t (S.initialState r) u r,
    Iff.rfl⟩

end WantedExt.Biology.DynamicalCompensationWanted
