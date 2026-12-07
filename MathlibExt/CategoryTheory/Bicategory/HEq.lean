/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Heterogeneous composition and whiskering in a bicategory

Endpoint-safe composition congruence for bicategorical 1-cells. Ordinary
category composition congruence requires a `Category`, whereas this result
uses only the native weak bicategory structure.

The declarations are relocated unchanged from
`MathlibExt.CategoryTheory.Tricategory.Duality.HEqSplit`; that module re-exports
this neutral owner so existing imports retain the same public name.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open scoped CategoryTheory.Bicategory

/-- Transport of a bare pasting `f ≫ g` along equalities of its 1-cells. -/
theorem heq_bicat_comp {H : Type*} [Bicategory H] {X Y Z X' Y' Z' : H}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hX; subst hY; subst hZ; rw [eq_of_heq hf, eq_of_heq hg]

/-- Transport of a bare left whisker `χ ◁ Γ` along equalities of its 1-cells.

The whiskered 2-cell's endpoints are indices, so they need their own equality
hypotheses. Eliminate each `Eq` by `subst` before the final `rw`, so no mixed
staged/composite `≫` motive is ever formed. -/
theorem heq_whiskerLeft {H : Type*} [Bicategory H] {A B C : H}
    {χ χ' : A ⟶ B} (hChi : χ = χ')
    {M M' : B ⟶ C} (hM : M = M')
    {N N' : B ⟶ C} (hN : N = N')
    {Γ : M ⟶ N} {Γ' : M' ⟶ N'} (hΓ : HEq Γ Γ') :
    HEq (χ ◁ Γ) (χ' ◁ Γ') := by
  subst hChi; subst hM; subst hN; rw [eq_of_heq hΓ]

/-- Transport of a bare right whisker `Γ ▷ α` along equalities of its 1-cells.

Mirror of `heq_whiskerLeft`: the whiskered 2-cell's endpoints and the tail
1-cell are indices. Eliminate each `Eq` by `subst` before the final `rw`, so
no mixed staged/composite `≫` motive is ever formed. -/
theorem heq_whiskerRight {H : Type*} [Bicategory H] {A B C : H}
    {M M' : A ⟶ B} (hM : M = M')
    {N N' : A ⟶ B} (hN : N = N')
    {α α' : B ⟶ C} (hα : α = α')
    {Γ : M ⟶ N} {Γ' : M' ⟶ N'} (hΓ : HEq Γ Γ') :
    HEq (Γ ▷ α) (Γ' ▷ α') := by
  subst hM; subst hN; subst hα; rw [eq_of_heq hΓ]

end CategoryTheory.Bicategory
