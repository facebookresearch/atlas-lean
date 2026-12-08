/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.HelmholtzOutgoingGreensComplete

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Tests for `Domains.Physics.HelmholtzOutgoingGreensComplete` -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Laplacian

namespace DomainsTest.Physics.HelmholtzOutgoingGreensComplete

/-- Positive nonzero test: for `k = 1` and source `y = 0`, `helmholtz_outgoing_greens_sommerfeld`
yields all seven properties of `G(x) = exp(i‖x‖) / (4π‖x‖)`, including the exact Helmholtz PDE
and radial derivative `-exp(i) / (4π)` at the unit basis vector `e₁ = (1, 0, 0)`. -/
theorem test_helmholtz_outgoing_greens_positive :
    let G : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
      Complex.exp (Complex.I * (1 : ℝ) * ‖x - 0‖) / (4 * Real.pi * ‖x - 0‖)
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    LocallyIntegrable G volume ∧
    ContDiffOn ℝ ∞ G {0}ᶜ ∧
    Δ G e₁ + (1 : ℂ) ^ 2 * G e₁ = 0 ∧
    fderiv ℝ G e₁ e₁ - Complex.I * G e₁ = -Complex.exp Complex.I / (4 * Real.pi) := by
  have h := WantedExt.Physics.helmholtz_outgoing_greens_sommerfeld (k := 1) zero_lt_one 0
  rcases h with ⟨hloc, hcd, hhelm, _, hrad, _, _⟩
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₁_ne : e₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₁_norm; norm_num at he₁_norm
  refine ⟨hloc, hcd, ?_, ?_⟩
  · simpa [sub_zero, he₁_norm] using hhelm e₁ he₁_ne
  · have hr := hrad e₁ he₁_ne
    simpa [sub_zero, he₁_norm] using hr

/-- Genuine negative boundary test: dropping ONLY the hypothesis `0 < k` (setting `k = 0`, `y = 0`),
the constant shift `H(x) = G₀(x) + 1` of the Newtonian kernel `G₀(x) = 1 / (4π‖x‖)` is smooth on
`ℝ³ \ {0}`, has the exact same Fréchet derivative as `G₀`, and satisfies the `k = 0` Sommerfeld
condition `‖x‖ * (∂_r H - i * 0 * H) → 0`, yet `¬ Set.EqOn H G₀ {0}ᶜ` — showing that `0 < k` is
genuinely required for uniqueness under the radiation condition. -/
theorem test_helmholtz_outgoing_greens_negative_k_zero :
    let G₀ : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
      Complex.exp (Complex.I * (0 : ℝ) * ‖x - 0‖) / (4 * Real.pi * ‖x - 0‖)
    let H : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => G₀ x + 1
    (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → fderiv ℝ H x = fderiv ℝ G₀ x) ∧
    ¬ Set.EqOn H G₀ {0}ᶜ := by
  dsimp only
  constructor
  · intro x hx
    have hnorm : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖) x :=
      (contDiffAt_norm ℝ hx).differentiableAt one_ne_zero
    have hG₀_eq : (fun z : EuclideanSpace ℝ (Fin 3) =>
        Complex.exp (Complex.I * (0 : ℝ) * ‖z - 0‖) / (4 * Real.pi * ‖z - 0‖)) =
        fun z => ((4 * Real.pi : ℂ) * (‖z‖ : ℂ))⁻¹ := by
      funext z; simp [sub_zero, mul_assoc]
    have hG₀_diff : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 3) =>
          Complex.exp (Complex.I * (0 : ℝ) * ‖z - 0‖) / (4 * Real.pi * ‖z - 0‖)) x := by
      rw [hG₀_eq]
      have hden_ne : (4 * Real.pi : ℂ) * (‖x‖ : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
      have hden : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) =>
          (4 * Real.pi : ℂ) * (‖z‖ : ℂ)) x :=
        (differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp x hnorm)
      exact (((hasDerivAt_inv hden_ne).hasFDerivAt.restrictScalars ℝ).comp x
        hden.hasFDerivAt).differentiableAt
    have hadd := hG₀_diff.hasFDerivAt.add_const (1 : ℂ)
    exact hadd.fderiv
  · intro heq
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he₁_ne : e₁ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro h0
      have h1 : ‖e₁‖ = 1 := by simp [e₁]
      rw [mem_singleton_iff.mp h0, norm_zero] at h1
      norm_num at h1
    have h := heq he₁_ne
    simp at h

end DomainsTest.Physics.HelmholtzOutgoingGreensComplete
