/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.TimeDependentSIREradication

/-!
# Tests for the controlled SIR model with time-dependent rates

The empty population `S = I = 0` solves the controlled system from `(0, 0)` for any rates,
control and starting time. Constant controls `0` and `1` are admissible. The Hamiltonian is `-1`
at the zero gradient; at the gradient of `t` it is `-2` (the `-∂ₜu` term), and at the gradient
of `x` it is `β(t) x y + x - 1` (the transmission term plus the control term `x (∂ₓu)₊`).
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.TimeDependentSIREradication

open Domains.Biology.Epidemiology.TimeDependentSIREradication Set

/-- The empty population solves the controlled system from `(0, 0)`. -/
example (β γ α : ℝ → ℝ) (t : ℝ) : IsFlow β γ α 0 0 t (fun _ => 0) (fun _ => 0) where
  continuousOn_S := continuousOn_const
  continuousOn_I := continuousOn_const
  S_eq _ _ := by simp
  I_eq _ _ := by simp

/-- No vaccination is an admissible control. -/
example : IsAdmissibleControl fun _ => 0 :=
  isAdmissibleControl_const ⟨le_rfl, zero_le_one⟩

/-- Full vaccination is an admissible control. -/
example : IsAdmissibleControl fun _ => 1 :=
  isAdmissibleControl_const ⟨zero_le_one, le_rfl⟩

/-- At the zero gradient the Hamiltonian is `-1`. -/
example (β γ : ℝ → ℝ) (z : StateTime) (r : ℝ) : hamiltonian β γ z r 0 = -1 := by
  simp [hamiltonian]

/-- At the gradient of the time coordinate the Hamiltonian is `-2`: the `-∂ₜu` term. -/
example (β γ : ℝ → ℝ) (z : StateTime) (r : ℝ) :
    hamiltonian β γ z r (EuclideanSpace.proj 2) = -2 := by
  simp [hamiltonian]
  norm_num

/-- At the gradient of the susceptible coordinate the Hamiltonian is `β(t) x y + x - 1`. -/
example (β γ : ℝ → ℝ) (z : StateTime) (r : ℝ) :
    hamiltonian β γ z r (EuclideanSpace.proj 0) = β (z 2) * z 0 * z 1 + z 0 - 1 := by
  simp [hamiltonian]

/-- The value functions are nonnegative. -/
example (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ : ℝ) (z : StateTime) :
    0 ≤ upperValue Φ μ z ∧ 0 ≤ lowerValue Φ μ z :=
  ⟨upperValue_nonneg Φ μ z, lowerValue_nonneg Φ μ z⟩

/-- The open region `(0, ∞) × (1, ∞) × (0, ∞)` is open and lies in the closed one. -/
example : IsOpen (openRegion 1) ∧ openRegion 1 ⊆ closedRegion 1 :=
  ⟨isOpen_openRegion 1, openRegion_subset_closedRegion 1⟩

end DomainsTest.Biology.Epidemiology.TimeDependentSIREradication
