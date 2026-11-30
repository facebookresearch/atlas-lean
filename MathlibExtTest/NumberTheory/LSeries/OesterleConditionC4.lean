/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleConditionC4

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleConditionC4`. -/

open MetaMathlibExt Complex Set OesterleFundamentalIdentity

namespace OesterleConditionC4Test

#check @oesterle_conditionC4_of_symSq

/-- With `M = N/(4π²)`, the conclusion is condition (C4) of `γ(s) = M^s Γ(s)²` for `Ψ`. -/
example (N : ℕ) (hN : 0 < N) {ψ : ℕ → ℂ} {L : ℂ → ℂ}
    (hψsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable ψ s)
    (hL : ∀ s : ℂ, 2 < s.re → L s = LSeries ψ s)
    (hS : ∃ S : ℂ → ℂ, (∃ V : Set ℂ, IsOpen V ∧ {w : ℂ | 2 ≤ w.re} ⊆ V ∧ DifferentiableOn ℂ S V) ∧
      S 2 ≠ 0 ∧
      (∀ σ₁ : ℝ, ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < Real.pi / 2 ∧
        ∀ w : ℂ, 2 ≤ w.re → w.re ≤ σ₁ → 2 ≤ |w.im| → ‖S w‖ ≤ C * Real.exp (c * |w.im|)) ∧
      ∀ w : ℂ, 4 < w.re →
        S w = L (w / 2) * (riemannZeta (w - 1) * ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (1 - w)))) :
    ∃ (V : Set ℂ) (Ψ' : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
      DifferentiableOn ℂ Ψ' V ∧ (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s) ∧
      RapidDecayInStrips
        (fun s => (((N : ℝ) / (4 * Real.pi ^ 2) : ℝ) : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1) ∧
      Ψ' 1 = 0 ∧ deriv Ψ' 1 ≠ 0 :=
  oesterle_conditionC4_of_symSq N (by positivity) hψsum hL hS

end OesterleConditionC4Test
