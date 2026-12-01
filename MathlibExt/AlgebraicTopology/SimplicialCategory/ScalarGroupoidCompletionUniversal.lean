/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarGroupoidCompletionLift

/-!
# Universal property of degreewise groupoid completion

For small simplicial categories `C,D`, if every evaluated category of `D` is a groupoid,
precomposition with the completion unit gives a bijection between enriched functors `object C ⟶ D`
and enriched functors `C ⟶ D`. Its inverse is degreewise groupoid extension. Both inverse identities
hold for enriched functors, including their object functions and Hom maps.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion

variable {C D : Carrier.{u}}

/-- For a simplicial category `C`, degree `q` and an object of its completed degreewise category,
the object of `C` obtained by unwrapping the completion and degreewise object labels. -/
def originalVertex (q : SimplexCategoryᵒᵖ) (a : category C q) : C := a.as.as.obj

/-- For a simplicial category `C`, degree `q` and object `x`, unwrapping the completed vertex
`vertex C q x` returns `x`. -/
theorem originalVertex_vertex (q : SimplexCategoryᵒᵖ) (x : C) :
    originalVertex (C := C) q (vertex C q x) = x := rfl

/-- For a simplicial category `C`, degree `q` and completed object `a`, taking the completed
vertex of its unwrapped object returns `a`. -/
theorem vertex_originalVertex (q : SimplexCategoryᵒᵖ) (a : category C q) :
    vertex C q (originalVertex (C := C) q a) = a := by
  cases a
  rfl

/-- For an enriched functor `H : object C ⟶ D` and degree `q`, the ordinary functor from `category
C q` to `SSet.ScalarObject D q` obtained by its degree-`q` Hom maps and unwrapping source
object labels. -/
def nativeFunctor (H : object C ⟶ D) (q : SimplexCategoryᵒᵖ) :
    category C q ⥤ SSet.ScalarObject D q where
  obj a := ⟨H.obj (originalVertex (C := C) q a)⟩
  map {a b} h := (H.map (originalVertex (C := C) q a) (originalVertex (C := C) q b)).app q h
  map_id a := by
    exact congr($(H.map_id (originalVertex (C := C) q a)).app q PUnit.unit)
  map_comp {a b c} f g := by
    exact congr($(H.map_comp (originalVertex (C := C) q a)
      (originalVertex (C := C) q b) (originalVertex (C := C) q c)).app q (f, g))

/-- For an enriched functor `H : object C ⟶ D` and degree `q`, the degreewise inclusion followed
by `nativeFunctor H q` equals the degreewise ordinary functor of `unit C ≫ H`. -/
theorem scalarUnit_nativeFunctor (H : object C ⟶ D) (q : SimplexCategoryᵒᵖ) :
    scalarUnit C q ⋙ nativeFunctor H q = SSet.scalarFunctor (unit C ≫ H) q := by
  apply Functor.hext (F := scalarUnit C q ⋙ nativeFunctor H q)
    (G := SSet.scalarFunctor (unit C ≫ H) q) (fun _ => rfl)
  intro x y a
  rfl

variable [∀ q, IsGroupoid (SSet.ScalarObject D q)]

/-- If every degreewise category of `D` is a groupoid, then for `H : object C ⟶ D` and degree `q`,
extension of the restriction `unit C ≫ H` equals `nativeFunctor H q`. -/
theorem scalarLift_restriction (H : object C ⟶ D) (q : SimplexCategoryᵒᵖ) :
    scalarLift (unit C ≫ H) q = nativeFunctor H q := by
  let _ : Groupoid (SSet.ScalarObject D q) := Groupoid.ofIsGroupoid
  exact (FreeGroupoid.lift_unique (SSet.scalarFunctor (unit C ≫ H) q)
    (nativeFunctor H q) (scalarUnit_nativeFunctor H q)).symm

/-- If every degreewise category of `D` is a groupoid, then for an enriched functor `H : object C
⟶ D`, `lift (unit C ≫ H) = H`. -/
theorem lift_unit (H : object C ⟶ D) : lift (unit C ≫ H) = H := by
  apply EnrichedFunctor.ext SSet.{u} (F := lift (unit C ≫ H)) (G := H) (fun _ => rfl)
  intro x y
  change liftHom (unit C ≫ H) x y ≫ eqToHom _ = H.map x y
  have hm : liftHom (unit C ≫ H) x y = H.map x y := by
    ext q a
    exact eq_of_heq (Functor.hcongr_hom (scalarLift_restriction H q) a)
  exact (congrArg (fun m => m ≫ eqToHom (rfl : (H.obj x ⟶[SSet.{u}] H.obj y) =
    (H.obj x ⟶[SSet.{u}] H.obj y))) hm).trans (Category.comp_id _)

/-- If every degreewise category of `D` is a groupoid, precomposition with `unit C` is a bijection
`(object C ⟶ D) ≃ (C ⟶ D)`, with inverse given by the enriched degreewise extension `lift`. -/
def homEquiv : (object C ⟶ D) ≃ (C ⟶ D) where
  toFun H := unit C ≫ H
  invFun := lift
  left_inv := lift_unit
  right_inv := unit_lift

/-- If every degreewise category of `D` is a groupoid, precomposition with `unit C` is injective
on enriched functors `object C ⟶ D`. -/
theorem unit_restriction_injective : Function.Injective (fun H : object C ⟶ D => unit C ≫ H) :=
  homEquiv.injective

end CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion
