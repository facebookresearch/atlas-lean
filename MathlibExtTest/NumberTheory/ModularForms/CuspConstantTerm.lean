/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CuspConstantTerm

open CongruenceSubgroup ModularForm
open scoped MatrixGroups

-- The constant term at the cusp `σ ∞`, and its limit property.
#check @ModularForm.cuspConstTerm
#check @ModularForm.tendsto_cuspConstTerm

-- It depends only on the bottom row of `σ` modulo `N`.
example {N : ℕ} {k : ℤ} (f : ModularForm (Gamma1 N) k) {σ σ' : SL(2, ℤ)}
    (h10 : ((σ' 1 0 : ℤ) : ZMod N) = σ 1 0) (h11 : ((σ' 1 1 : ℤ) : ZMod N) = σ 1 1) :
    cuspConstTerm f σ' = cuspConstTerm f σ :=
  cuspConstTerm_eq_of_bottomRow f h10 h11

-- The constant term at `σ ∞` and at `σ T ∞` agree.
example {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k) (σ : SL(2, ℤ)) :
    cuspConstTerm f (σ * ModularGroup.T) = cuspConstTerm f σ := by
  simpa using cuspConstTerm_mul_T_zpow f σ 1

-- The zero form has constant term `0` everywhere, and is a cusp form.
example {N : ℕ} [NeZero N] {k : ℤ} (σ : SL(2, ℤ)) :
    cuspConstTerm (0 : ModularForm (Gamma1 N) k) σ = 0 := by
  simpa using cuspConstTerm_smul (0 : ℂ) (0 : ModularForm (Gamma1 N) k) σ

example {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k)
    (h : ∀ σ : SL(2, ℤ), cuspConstTerm f σ = 0) : ∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑f :=
  exists_cuspForm_of_cuspConstTerm_eq_zero f h
