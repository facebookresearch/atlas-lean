/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Chenciner–Montgomery figure-eight choreography -/

namespace WantedExt.Physics.CelestialMechanics

open WantedExt.Physics.AstrophysicalFluids

/-- **Chenciner–Montgomery figure eight.** Planar three-body problem with `m₁ = m₂ = m₃ = 1` and
`G = 1`, and a period `T > 0`. There is a `T`-periodic collision-free solution `q`
(`cmNBodySolves` on all of `ℝ`) with centre of mass at the origin and zero angular momentum,
which is not a relative equilibrium (the mutual distances are not all constant), and a
`T`-periodic `C²` curve `x` such that `q₁(t) = x(t)`, `q₂(t) = x(t + T/3)`, `q₃(t) = x(t + 2T/3)`.
The curve `Γ = x(ℝ)` is a figure eight: it is symmetric under both reflections `(a, b) ↦ (-a, b)`
and `(a, b) ↦ (a, -b)`, and on one period `x` is injective except for exactly one double point,
at the origin. The solution extends by the symmetries a minimizer of the action
`∫₀^{T/12} (K + U) dt` (`K = ½∑|q̇ᵢ|²`, `U = ∑_{i<j} 1/|qᵢ - qⱼ|`) among collision-free `C¹` paths
joining the labelled Euler set `E_k` (body `k` at the midpoint of the other two) to the labelled
isosceles set `M_i` (body `i` equidistant from the other two) with `k ≠ i`.

Source: A. Chenciner and R. Montgomery, "A remarkable periodic solution of the three-body
problem in the case of equal masses", Annals of Mathematics 152 (2000), 881–901,
doi:10.2307/2661357. -/
public theorem_wanted chenciner_montgomery_figure_eight (T : ℝ) (hT : 0 < T) :
    let one : Fin 3 → ℝ := fun _ => 1
    let refl₁ : cmPlane → cmPlane := fun a => WithLp.toLp 2 ![-(a 0), a 1]
    let refl₂ : cmPlane → cmPlane := fun a => WithLp.toLp 2 ![a 0, -(a 1)]
    let cross2 : cmPlane → cmPlane → ℝ := fun a b => a 0 * b 1 - a 1 * b 0
    let Euler : Fin 3 → Set (Fin 3 → cmPlane) := fun k =>
      {c | ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j ∧ c k = (1 / 2 : ℝ) • (c i + c j)}
    let Iso : Fin 3 → Set (Fin 3 → cmPlane) := fun i =>
      {c | ∃ j l : Fin 3, j ≠ i ∧ l ≠ i ∧ j ≠ l ∧ ‖c i - c j‖ = ‖c i - c l‖}
    let action : (ℝ → Fin 3 → cmPlane) → ℝ := fun γ =>
      ∫ t in (0 : ℝ)..T / 12,
        (cmKinetic one (fun i => deriv (fun s => γ s i) t) + cmForceFunction 1 one (γ t))
    ∃ (q : ℝ → Fin 3 → cmPlane) (x : ℝ → cmPlane),
      cmNBodySolves 1 one q Set.univ ∧ Function.Periodic q T ∧
      (∀ t, ∑ i, q t i = 0) ∧
      (∀ t, ∑ i, cross2 (q t i) (deriv (fun s => q s i) t) = 0) ∧
      ¬ (∀ t, ∀ i j : Fin 3, ‖q t i - q t j‖ = ‖q 0 i - q 0 j‖) ∧
      ContDiff ℝ 2 x ∧ Function.Periodic x T ∧
      (∀ t, q t 0 = x t ∧ q t 1 = x (t + T / 3) ∧ q t 2 = x (t + 2 * T / 3)) ∧
      (∀ a ∈ Set.range x, refl₁ a ∈ Set.range x ∧ refl₂ a ∈ Set.range x) ∧
      (∃ t₁ t₂ : ℝ, t₁ ∈ Set.Ico 0 T ∧ t₂ ∈ Set.Ico 0 T ∧ t₁ < t₂ ∧ x t₁ = 0 ∧ x t₂ = 0 ∧
        ∀ s₁ ∈ Set.Ico 0 T, ∀ s₂ ∈ Set.Ico 0 T, s₁ < s₂ → x s₁ = x s₂ →
          s₁ = t₁ ∧ s₂ = t₂) ∧
      ∃ (s₀ : ℝ) (k i : Fin 3), k ≠ i ∧ q s₀ ∈ Euler k ∧ q (s₀ + T / 12) ∈ Iso i ∧
        ∀ γ : ℝ → Fin 3 → cmPlane, ContDiff ℝ 1 γ →
          (∀ t ∈ Set.Icc 0 (T / 12), ∀ a b : Fin 3, a ≠ b → γ t a ≠ γ t b) →
          γ 0 ∈ Euler k → γ (T / 12) ∈ Iso i → action (fun t => q (s₀ + t)) ≤ action γ

end WantedExt.Physics.CelestialMechanics
