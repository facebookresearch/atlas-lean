/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.PrimitiveFormsTypeKEpsilon

open CongruenceSubgroup ModularFormClass UpperHalfPlane CuspForm

#check @CuspForm.typeSubmodule
#check @CuspForm.levelRaise
#check @CuspForm.oldSubmodule
#check @CuspForm.petersson
#check @CuspForm.IsNewform
#check @CuspForm.IsNormalizedNewform

-- The zero form is not primitive: it is nonzero by definition.
example (N : ℕ) (k : ℤ) (ε : DirichletCharacter ℂ N) :
    ¬ IsNormalizedNewform ε (0 : CuspForm (Gamma1 N) k) :=
  fun h => h.2.1 rfl

-- Raising the level by `d = 1` from `Γ₁(N)` to `Γ₁(N)` is the identity, as `d^(k-1) g(1 · z) = g(z)`.
example (N : ℕ) (k : ℤ) (g : CuspForm (Gamma1 N) k) (τ : ℍ) :
    levelRaise one_pos (by rw [mul_one]) g τ = g τ := by
  rw [levelRaise_apply]
  have : diagNat 1 one_pos • τ = τ := UpperHalfPlane.ext (by rw [coe_diagNat_smul]; simp)
  rw [this]
  simp

-- `z ↦ 2z` on the upper half-plane.
example (τ : ℍ) : ((diagNat 2 two_pos • τ : ℍ) : ℂ) = 2 * τ := by
  rw [coe_diagNat_smul]; norm_num
