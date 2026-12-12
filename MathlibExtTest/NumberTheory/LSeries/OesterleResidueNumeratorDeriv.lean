/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueNumeratorDeriv

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleResidueNumeratorDeriv`. -/

namespace OesterleResidueNumeratorDerivTest

#check @MetaMathlibExt.OesterleFundamentalIdentity.hasDerivAt_residueNumerator

open MetaMathlibExt.OesterleFundamentalIdentity in
/-- With `Ψ₁` holomorphic at `1`, the residue numerator is holomorphic at `1`. -/
example {α β α' β' : ℕ → ℂ}
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) {Ψ₁ : ℂ → ℂ} (hΨ₁ : AnalyticAt ℂ Ψ₁ 1)
    (hΨ₁1 : Ψ₁ 1 ≠ 0) :
    AnalyticAt ℂ
      (fun s => (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Complex.Gamma s ^ 2 * Ψ₁ s) *
        partialEuler α β α' β' U s) 1 :=
  (analyticAt_residueNumerator hC2 U hd hM hΨ₁ hΨ₁1).2.2.1

#check @MetaMathlibExt.OesterleFundamentalIdentity.analyticAt_residueNumerator_of_fundamental

end OesterleResidueNumeratorDerivTest
