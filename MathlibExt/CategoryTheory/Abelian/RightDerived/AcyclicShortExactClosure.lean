/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.LongExact

/-!
# Acyclic cokernels in a short exact sequence

For an additive functor `G`, if the first two objects of a short exact sequence are
`G`-acyclic, so is the third. This is the dimension-shifting step for the cycles of a
bounded-below acyclic complex whose terms are `G`-acyclic.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [HasInjectiveResolutions D]
variable {E : Type u₂} [Category.{v₂} E] [Abelian E]
variable (G : D ⥤ E) [G.Additive]

/-- **Acyclicity of a short-exact cokernel.**

The cokernel object of a short exact sequence of `G`-acyclic objects is
`G`-acyclic, with no exactness assumption on `G`.

Source: derived here. -/
theorem rightDerived_isZero_cokernel_of_shortExact
    (S : ShortComplex D) (hS : S.ShortExact)
    (h₁ : ∀ n : ℕ, IsZero ((G.rightDerived (n + 1)).obj S.X₁))
    (h₂ : ∀ n : ℕ, IsZero ((G.rightDerived (n + 1)).obj S.X₂))
    (n : ℕ) : IsZero ((G.rightDerived (n + 1)).obj S.X₃) := by
  obtain ⟨w, h⟩ := RDexact_C G (n + 1) S hS
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  exact h.isZero_of_both_isZero (h₂ n) (h₁ (n + 1))

end CategoryTheory.Functor
