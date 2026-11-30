/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleTheoremTwo

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleTheoremTwo`. -/

open MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity

namespace OesterleTheoremTwoTest

#check @oesterle_theorem_two

/-- The constant of Théorème 2 does not depend on the discriminant: one `c` serves for every `d`
and every `G`. -/
example {M : ℝ} (hM : 0 < M) {ψ : ℕ → ℂ}
    (hC1ψ : ∀ n : ℕ, n ≠ 0 → ‖ψ n‖ ≤ √(n : ℝ) * zetaTwoSqCoeffs n)
    (hC4 : ∃ (V : Set ℂ) (Ψ' : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
      DifferentiableOn ℂ Ψ' V ∧ (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s) ∧
      RapidDecayInStrips (fun s => (M : ℂ) ^ s * Complex.Gamma s ^ 2 * Ψ' s) (Set.Ici 1) ∧
      Ψ' 1 = 0 ∧ deriv Ψ' 1 ≠ 0) :
    ∃ c : ℝ, 0 < c :=
  let ⟨c, hc, _⟩ := oesterle_theorem_two hM hC1ψ hC4
  ⟨c, hc⟩

end OesterleTheoremTwoTest
