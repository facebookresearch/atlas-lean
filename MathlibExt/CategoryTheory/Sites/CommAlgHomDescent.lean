/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Descent of commutative algebra homomorphisms

For a presheaf of commutative `R`-algebras on a category `C`, a presieve on which
its underlying sections have unique amalgamations also has unique amalgamations
of maps from a fixed commutative `R`-algebra. The glued function preserves the
ring operations and the structural map from `R` by uniqueness of section gluing.
-/

public section

namespace CategoryTheory

open Opposite

universe u v r w

variable {C : Type u} [Category.{v} C] {R : Type r} [CommRing R]

/-- Let `P` be a presheaf of commutative `R`-algebras and `S` a presieve on `X`.
If the underlying type-valued presheaf of `P` satisfies the sheaf condition for `S`,
then so does `U ↦ (A ⟶ P.obj (op U))` for every fixed `A : CommAlgCat R`. Its unique
amalgamation is obtained by amalgamating each section evaluated at an element of `A`;
the resulting function preserves zero, one, addition, multiplication and the `R`-algebra map.
The site, base ring and algebra carrier universes are independent. -/
theorem commAlgHomPresheaf_isSheafFor (A : CommAlgCat.{w} R) (P : Cᵒᵖ ⥤ CommAlgCat.{w} R)
    {X : C} (S : Presieve X) (hS : S.IsSheafFor (P ⋙ forget (CommAlgCat.{w} R))) :
    S.IsSheafFor (P ⋙ coyoneda.obj (op A)) := by
  intro x hx
  let evaluated (a : A) : S.FamilyOfElements (P ⋙ forget (CommAlgCat.{w} R)) :=
    fun _ f hf ↦ (x f hf).hom a
  have compatible (a : A) : (evaluated a).Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    exact congrArg (fun q ↦ q.hom a) (hx g₁ g₂ hf₁ hf₂ hcomm)
  choose glue glues unique using fun a ↦ hS (evaluated a) (compatible a)
  let glued (a : A) : P.obj (op X) := glue a
  let alg : A →ₐ[R] P.obj (op X) :=
    { toFun := glued
      map_zero' := by
        symm
        apply unique
        intro Y f hf
        exact (P.map f.op).hom.map_zero.trans (x f hf).hom.map_zero.symm
      map_one' := by
        symm
        apply unique
        intro Y f hf
        exact (P.map f.op).hom.map_one.trans (x f hf).hom.map_one.symm
      map_add' a b := by
        symm
        apply unique
        intro Y f hf
        change (P.map f.op).hom (glued a + glued b) = (x f hf).hom (a + b)
        have ha : (P.map f.op).hom (glued a) = (x f hf).hom a := glues a f hf
        have hb : (P.map f.op).hom (glued b) = (x f hf).hom b := glues b f hf
        rw [map_add, map_add, ha, hb]
      map_mul' a b := by
        symm
        apply unique
        intro Y f hf
        change (P.map f.op).hom (glued a * glued b) = (x f hf).hom (a * b)
        have ha : (P.map f.op).hom (glued a) = (x f hf).hom a := glues a f hf
        have hb : (P.map f.op).hom (glued b) = (x f hf).hom b := glues b f hf
        rw [map_mul, map_mul, ha, hb]
      commutes' c := by
        symm
        apply unique
        intro Y f hf
        exact ((P.map f.op).hom.commutes c).trans ((x f hf).hom.commutes c).symm }
  refine ⟨CommAlgCat.ofHom alg, ?_, ?_⟩
  · intro Y f hf
    exact CommAlgCat.hom_ext (AlgHom.ext fun a ↦ glues a f hf)
  · intro t ht
    apply CommAlgCat.hom_ext
    ext a
    apply unique
    intro Y f hf
    exact congrArg (fun q ↦ q.hom a) (ht f hf)

end CategoryTheory
