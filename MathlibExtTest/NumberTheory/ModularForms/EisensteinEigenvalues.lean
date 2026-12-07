/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.EisensteinEigenvalues

/-! Tests for `MathlibExt.NumberTheory.ModularForms.EisensteinEigenvalues`. -/

open CongruenceSubgroup ModularForm

#check @exists_dirichletCharacters_of_not_cuspForm
#check @heckeTGamma1_eq_smul

-- Weight one: the eigenvalues are `ψ(p) + χ(p)`.
example {N : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N} {f : ModularForm (Gamma1 N) 1}
    (hf : HasNebentypus ε f) {a : ℕ → ℂ} (ha : SatisfiesHeckeRecurrence ε f a)
    (hcusp : ¬ ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ ψ χ : DirichletCharacter ℂ N, ψ * χ = ε ∧
      ∀ p, p.Prime → ¬ p ∣ N → a p = ψ p + χ p := by
  obtain ⟨ψ, χ, h, hp⟩ := exists_dirichletCharacters_of_not_cuspForm hf ha hcusp
  exact ⟨ψ, χ, h, fun p hp' hpN => by simpa using hp p hp' hpN⟩

-- The eigenvalue equation at level `4` and `p = 3`.
example {ε : DirichletCharacter ℂ 4} {f : ModularForm (Gamma1 4) 2} (hf : HasNebentypus ε f)
    {a : ℕ → ℂ} (ha : SatisfiesHeckeRecurrence ε f a) :
    heckeTGamma1 Nat.prime_three f = a 3 • f :=
  heckeTGamma1_eq_smul hf ha Nat.prime_three (by decide)
