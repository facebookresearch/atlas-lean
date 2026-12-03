/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
-- Adapted from SyntheticGeometry; extensionality allows an independent presheaf universe.
/-
Adapted from
`SyntheticGeometry/CategoryTheory/Yoneda/RepresentableBy.lean`
(Apache License 2.0).
-/

module

public import Mathlib.CategoryTheory.Yoneda

/-!
# Computation rules for transported representability

These pointwise rules use Mathlib's chosen representation and its transport across
a natural isomorphism. A natural transformation out of a represented presheaf is
determined by its value on the universal element. This last statement allows the
presheaf's value universe to differ from the category's morphism universe.
-/

@[expose] public section

namespace CategoryTheory.Functor

universe v u w

variable {C : Type u} [Category.{v} C]

/-- Transporting representability applies the component isomorphism after the original
representing equivalence. -/
@[simp]
theorem RepresentableBy.ofIso_homEquiv_apply
    {F G : Cᵒᵖ ⥤ Type w} {X Y : C}
    (e : F.RepresentableBy Y) (i : F ≅ G) (f : X ⟶ Y) :
    (e.ofIso i).homEquiv f =
      (i.app (Opposite.op X)).hom (e.homEquiv f) := rfl

/-- Transporting along the inverse presheaf isomorphism applies its inverse component. -/
@[simp]
theorem RepresentableBy.ofIso_symm_homEquiv_apply
    {F G : Cᵒᵖ ⥤ Type w} {X Y : C}
    (e : F.RepresentableBy Y) (i : G ≅ F) (f : X ⟶ Y) :
    (e.ofIso i.symm).homEquiv f =
      (i.app (Opposite.op X)).toEquiv.symm (e.homEquiv f) := by
  rw [RepresentableBy.ofIso_homEquiv_apply]
  exact congrFun (Iso.toEquiv_symm_fun (i.app (Opposite.op X))).symm
    (e.homEquiv f)

/-- A natural transformation from a represented presheaf is determined by its value on the
universal element, independently of the presheaf's value universe. -/
theorem RepresentableBy.natTrans_ext
    {F G : Cᵒᵖ ⥤ Type w} {Y : C}
    (e : F.RepresentableBy Y) {α β : F ⟶ G}
    (h : α.app (Opposite.op Y) (e.homEquiv (𝟙 Y)) =
      β.app (Opposite.op Y) (e.homEquiv (𝟙 Y))) :
    α = β := by
  ext X x
  obtain ⟨f, rfl⟩ := (@e.homEquiv X.unop).surjective x
  rw [e.homEquiv_eq]
  exact (α.naturality_apply f.op _).trans
    ((congrArg (fun z ↦ G.map f.op z) h).trans (β.naturality_apply f.op _).symm)

end CategoryTheory.Functor
