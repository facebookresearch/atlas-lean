/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Elements in a chosen limiting fan of abelian groups

The native corepresentation of the forgetful functor by `ULift ℤ` turns
the universal property of any chosen limiting fan into element existence
and uniqueness. The universe and the chosen cone point are preserved.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u w

namespace CategoryTheory.Limits.Fan.IsLimit

variable {I : Type w} {F : I → Ab.{u}} {c : Fan F} (hc : CategoryTheory.Limits.IsLimit c)

/-- Every family of coordinates is an element of the same chosen limit
fan. The native `ULift ℤ` corepresentation handles arbitrary group universes. -/
theorem ab_exists_element (x : ∀ i, F i) :
    ∃ y : c.pt, ∀ i, c.proj i y = x i := by
  let f (i : I) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F i :=
    AddCommGrpCat.ofHom (uliftZMultiplesHom (F i) (x i))
  let l : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ c.pt := Fan.IsLimit.lift hc f
  refine ⟨l ⟨(1 : ℤ)⟩, ?_⟩
  intro i
  have h := ConcreteCategory.congr_hom (Fan.IsLimit.fac hc f i) ⟨(1 : ℤ)⟩
  change c.proj i (l ⟨(1 : ℤ)⟩) = (1 : ℤ) • x i at h
  simpa only [one_zsmul] using h

/-- Equality of all coordinates implies equality of actual elements of
the same chosen limit fan. -/
theorem ab_element_ext {x y : c.pt} (h : ∀ i, c.proj i x = c.proj i y) : x = y := by
  let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ c.pt :=
    AddCommGrpCat.ofHom (uliftZMultiplesHom c.pt x)
  let g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ c.pt :=
    AddCommGrpCat.ofHom (uliftZMultiplesHom c.pt y)
  have hfg : f = g := Fan.IsLimit.hom_ext hc f g (by
    intro i
    ext z
    change (c.proj i).hom (z.down • x) = (c.proj i).hom (z.down • y)
    rw [map_zsmul, map_zsmul, h i])
  apply (uliftZMultiplesHom c.pt).injective
  exact congrArg (fun f => f.hom) hfg

end CategoryTheory.Limits.Fan.IsLimit
