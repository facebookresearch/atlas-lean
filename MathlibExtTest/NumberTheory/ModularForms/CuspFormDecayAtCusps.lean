/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CuspFormDecayAtCusps

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups

#check @CuspForm.exists_bound_petersson_smul

-- At level `5`, `γ T⁵ γ⁻¹ ∈ Γ₁(5)` for `γ = S`.
example : ModularGroup.S * ModularGroup.T ^ ((5 : ℕ) : ℤ) * ModularGroup.S⁻¹ ∈ Gamma1 5 :=
  CuspForm.conj_T_pow_mem_Gamma1 5 ModularGroup.S

-- The case `γ = 1`: decay at `∞` itself.
example {N : ℕ} (hN : 0 < N) {k : ℤ} (f g : CuspForm (Gamma1 N) k) :
    ∃ C A : ℝ, ∀ τ : ℍ, A ≤ τ.im →
      ‖petersson k f g ((1 : SL(2, ℤ)) • τ)‖ ≤
        C * Real.exp (-(2 * Real.pi / N) * τ.im) :=
  CuspForm.exists_bound_petersson_smul hN f g 1
