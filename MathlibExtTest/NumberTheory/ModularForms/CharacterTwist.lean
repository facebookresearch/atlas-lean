/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CharacterTwist

/-! Tests for `MathlibExt.NumberTheory.ModularForms.CharacterTwist`. -/

namespace CharacterTwistTest

open UpperHalfPlane
open scoped Manifold
#check @CuspForm.twistFun_properties

-- The translation matrix is `[[1, q], [0, 1]]`.
example (q : ℚ) :
    ((CuspForm.twistTranslate q : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, (q : ℝ); 0, 1] :=
  CuspForm.twistTranslate_val q

-- Slashing by the translation translates the argument.
example (k : ℤ) (f : ℍ → ℂ) (q : ℚ) (z : ℍ) :
    SlashAction.map k (CuspForm.twistTranslate q) f z = f ((q : ℝ) +ᵥ z) :=
  CuspForm.slash_twistTranslate k f q z

-- Vanishing at a cusp passes to scalar multiples and finite sums.
example {c : OnePoint ℝ} {k : ℤ} {g : Fin 3 → ℍ → ℂ} (hg : ∀ i, c.IsZeroAt (g i) k) (a : ℂ) :
    c.IsZeroAt (a • ∑ i, g i) k :=
  OnePoint.IsZeroAt.const_smul a (OnePoint.IsZeroAt.sum fun i _ ↦ hg i)

-- The `q`-expansion of the twist by a primitive character.
example {D : ℕ} [NeZero D] {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (χ n * (qExpansion 1 f).coeff n) •
      Function.Periodic.qParam 1 z ^ n) (CuspForm.twistFun k f χ z) :=
  (CuspForm.twistFun_properties f hΓ hχ).2.2 z

-- The twist is holomorphic.
example {D : ℕ} [NeZero D] {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (CuspForm.twistFun k f χ) :=
  (CuspForm.twistFun_properties f hΓ hχ).1

end CharacterTwistTest
