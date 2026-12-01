/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SiegelInjectivityDiameter

open Complex Matrix
open scoped Real

namespace Siegel

-- Lemme 3.2 on `𝔉_g`: `min(ρ(Ω), √(π/(3g))) = min(λ₁(Y⁻¹), √(π/(3g)))`.
example (g : ℕ) [NeZero g] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g) :
    min (⨅ mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0},
        √(((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) ⬝ᵥ
            (τ.map im)⁻¹ *ᵥ ((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) +
          (Int.cast ∘ mn.1.2 : Fin g → ℝ) ⬝ᵥ (τ.map im) *ᵥ (Int.cast ∘ mn.1.2)))
      √(π / (3 * g)) = min √(hτ.1.2.inv.succMin 0) √(π / (3 * g)) :=
  min_iInf_sqrt_quadForm_eq_min_sqrt_succMin_inv hτ hτ.1.2.inv

-- In genus one, `ρ(τ) ≥ min(λ₁(1/Im τ), √(π/3))`, so every `√N(m, n)` with `(m, n) ≠ 0` is at
-- least that minimum.
example {τ : Matrix (Fin 1) (Fin 1) ℂ} (hτ : τ ∈ fundamentalDomain 1)
    (mn : {mn : (Fin 1 → ℤ) × (Fin 1 → ℤ) // mn ≠ 0}) :
    min √(hτ.1.2.inv.succMin 0) √(π / (3 * (1 : ℕ))) ≤
      √(((Int.cast ∘ mn.1.1 : Fin 1 → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) ⬝ᵥ
            (τ.map im)⁻¹ *ᵥ ((Int.cast ∘ mn.1.1 : Fin 1 → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) +
          (Int.cast ∘ mn.1.2 : Fin 1 → ℝ) ⬝ᵥ (τ.map im) *ᵥ (Int.cast ∘ mn.1.2)) := by
  rw [← min_iInf_sqrt_quadForm_eq_min_sqrt_succMin_inv hτ hτ.1.2.inv]
  refine (min_le_left _ _).trans (ciInf_le ⟨0, ?_⟩ mn)
  rintro _ ⟨_, rfl⟩
  exact Real.sqrt_nonneg _

end Siegel

#print axioms Siegel.min_iInf_sqrt_quadForm_eq_min_sqrt_succMin_inv
