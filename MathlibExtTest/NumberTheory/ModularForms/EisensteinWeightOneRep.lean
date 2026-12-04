/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightOneRep

open MetaMathlibExt.DeligneSerre41

-- The matrices of `χ₁ ⊕ χ₂` are diagonal: their off-diagonal entries vanish.
example {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (diagRep χ₁ χ₂ σ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  rw [coe_diagRep]
  simp
