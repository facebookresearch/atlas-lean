/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs

@[expose] public section

namespace WantedExt.Biology.BloodFlowWanted

open scoped NNReal

structure ModelData where
  pressureCoefficient : ℝ
  pressureExponent : ℝ
  tubePressure : ℝ≥0 → ℝ
  conservativePressure : ℝ≥0 → ℝ
  momentumFlux : ℝ≥0 → ℝ → Option ℝ
  dampingQuotient : ℝ≥0 → ℝ → Option ℝ
  isVacuum : ℝ≥0 → Prop
  isSolution : (ℝ → ℝ → ℝ≥0) → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop

/-- The one-dimensional blood-flow model with viscous damping and a power-law tube
law is the data consisting of the following pressure laws, partial quotients,
vacuum predicate, and classical solution predicate. Fix `ρ > 0`, `α ≥ 1`, `μ > 0`,
`Aᵣ > 0`, `G₀ > 0`, and `β > 0`; `μ` is the damping coefficient proportional to
fluid viscosity. For nonnegative area `a`, the tube law is
`p(a) = G₀ ((a / Aᵣ)^(β / 2) - 1)`, and the conservative pressure is
`P(a) = P₀ a^γ`, where `P₀ = β G₀ / ((β + 2) ρ Aᵣ^(β / 2))` and
`γ = β / 2 + 1`. The inequality `γ > 1` is a consequence of `β > 0`.

The unknowns are `A : ℝ → ℝ → ℝ≥0` and `m u : ℝ → ℝ → ℝ`, with position first
and time second; `u` denotes the cross-section-averaged axial velocity. A triple
is a classical solution precisely when `m = A u` everywhere and, wherever
`A > 0`, the indicated partial derivatives exist and satisfy
`A_t + m_x = 0` and `m_t + α (m² / A)_x + P(A)_x = -μ m / A`.
The spatial derivative of the partial momentum flux is represented by a real
function agreeing with that flux on a neighborhood of the position in question,
with time fixed, and having the indicated derivative there.

An area is vacuum precisely when it is zero. Both quotients are represented by
`some` of their real formulas at positive area and by `none` at vacuum; they
receive no real value there. No balance law is imposed at vacuum.

Source: T. Li and K. Zhao, "Global existence and long-time behavior of entropy
weak solutions to a quasilinear hyperbolic blood flow model", Networks and
Heterogeneous Media 6(4) (2011), 625–646,
https://doi.org/10.3934/nhm.2011.6.625, Section 1, pp. 626–627, systems (1) and
(2), the tube law, pressure function (3), and definition of vacuum. -/
def_wanted one_dimensional_blood_flow_model_with_viscous_damping
    (ρ α μ Aᵣ G₀ β : ℝ)
    (hρ : 0 < ρ) (hα : 1 ≤ α) (hμ : 0 < μ)
    (hAᵣ : 0 < Aᵣ) (hG₀ : 0 < G₀) (hβ : 0 < β) :
    { model : ModelData //
      model.pressureCoefficient = β * G₀ / ((β + 2) * ρ * Real.rpow Aᵣ (β / 2)) ∧
      model.pressureExponent = β / 2 + 1 ∧
      (∀ a : ℝ≥0,
        model.tubePressure a = G₀ * (Real.rpow ((a : ℝ) / Aᵣ) (β / 2) - 1)) ∧
      (∀ a : ℝ≥0, model.conservativePressure a =
        model.pressureCoefficient * Real.rpow (a : ℝ) model.pressureExponent) ∧
      (∀ (a : ℝ≥0) (q : ℝ), model.momentumFlux a q =
        if 0 < a then some (q ^ 2 / (a : ℝ)) else none) ∧
      (∀ (a : ℝ≥0) (q : ℝ), model.dampingQuotient a q =
        if 0 < a then some (q / (a : ℝ)) else none) ∧
      (∀ a : ℝ≥0, model.isVacuum a ↔ a = 0) ∧
      ∀ (A : ℝ → ℝ → ℝ≥0) (m u : ℝ → ℝ → ℝ), model.isSolution A m u ↔
        (∀ x t : ℝ, m x t = (A x t : ℝ) * u x t) ∧
        ∀ x t : ℝ, 0 < A x t →
          ∃ a_t m_x m_t flux_x pressure_x v : ℝ, ∃ f : ℝ → ℝ,
            HasDerivAt (fun s => (A x s : ℝ)) a_t t ∧
            HasDerivAt (fun y => m y t) m_x x ∧
            HasDerivAt (fun s => m x s) m_t t ∧
            (∀ᶠ y in nhds x, model.momentumFlux (A y t) (m y t) = some (f y)) ∧
            HasDerivAt f flux_x x ∧
            HasDerivAt (fun y => model.conservativePressure (A y t)) pressure_x x ∧
            model.dampingQuotient (A x t) (m x t) = some v ∧
            a_t + m_x = 0 ∧
            m_t + α * flux_x + pressure_x = -μ * v }

end WantedExt.Biology.BloodFlowWanted
