/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Adapted from `SyntheticGeometry/Topos/PresheafChosenExponential.lean`
(Apache License 2.0), Author: @toskua.
Imports and module declarations are adapted to Lean and Mathlib 4.36.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Evaluation of chosen internal homs in a presheaf category

For any monoidal structure on type-valued presheaves, evaluation of a chosen internal hom by
`F` at `Q` is the type of maps `F ⊗ y(Q) ⟶ G`. For a Cartesian tensor this describes chosen
exponentials. Only `Closed F` is required; the formula does not pick a closed structure for the
whole presheaf category. The category's object, morphism, and selected value universes remain
independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.Functor

universe v u w

variable {C : Type u} [Category.{v} C]
variable [MonoidalCategory (Cᵒᵖ ⥤ Type (max (max w u) v))]

/-- The explicit hom-valued presheaf underlying exponentiation by `F`, using universe-lifted
representables. -/
noncomputable def chosenExp (F G : Cᵒᵖ ⥤ Type (max (max w u) v)) :
    Cᵒᵖ ⥤ Type (max (max w u) v) where
  obj Q := F ⊗ CategoryTheory.uliftYoneda.{max w u}.obj Q.unop ⟶ G
  map {Q R} f := TypeCat.ofHom fun
      (h : F ⊗ CategoryTheory.uliftYoneda.{max w u}.obj Q.unop ⟶ G) ↦
        (F ◁ CategoryTheory.uliftYoneda.{max w u}.map f.unop) ≫ h
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro h
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro h
    simp [Category.assoc]

/-- The Yoneda lemma followed by the exponential adjunction compares an element of any chosen
internal hom with a map out of the tensor with a representable. -/
noncomputable def expObjEquivChosenExpObj (F G : Cᵒᵖ ⥤ Type (max (max w u) v))
    [Closed F] (Q : Cᵒᵖ) : ((ihom F).obj G).obj Q ≃ (chosenExp.{v, u, w} F G).obj Q where
  toFun x := MonoidalClosed.uncurry
    (CategoryTheory.uliftYonedaEquiv.{max w u}.symm x)
  invFun h := CategoryTheory.uliftYonedaEquiv.{max w u} (MonoidalClosed.curry h)
  left_inv x := by
    change CategoryTheory.uliftYonedaEquiv.{max w u}
      (MonoidalClosed.curry (MonoidalClosed.uncurry
        (CategoryTheory.uliftYonedaEquiv.{max w u}.symm x))) = x
    rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
  right_inv h := by
    change F ⊗ CategoryTheory.uliftYoneda.{max w u}.obj Q.unop ⟶ G at h
    change MonoidalClosed.uncurry
      (CategoryTheory.uliftYonedaEquiv.{max w u}.symm
        (CategoryTheory.uliftYonedaEquiv.{max w u} (MonoidalClosed.curry h))) = h
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]

/-- Evaluation of a chosen presheaf internal hom is naturally maps out of the tensor with the
represented test object. -/
noncomputable def expObjIsoChosenExp (F G : Cᵒᵖ ⥤ Type (max (max w u) v))
    [Closed F] : (ihom F).obj G ≅ chosenExp.{v, u, w} F G :=
  NatIso.ofComponents (fun Q ↦ (expObjEquivChosenExpObj.{v, u, w} F G Q).toIso)
    (fun {Q R} f ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      simp only [types_comp_apply]
      dsimp only [expObjEquivChosenExpObj, chosenExp]
      change MonoidalClosed.uncurry
          (CategoryTheory.uliftYonedaEquiv.{max w u}.symm
            (((ihom F).obj G).map f x)) =
        (F ◁ CategoryTheory.uliftYoneda.{max w u}.map f.unop) ≫
          MonoidalClosed.uncurry
            (CategoryTheory.uliftYonedaEquiv.{max w u}.symm x)
      rw [CategoryTheory.uliftYonedaEquiv_symm_map, MonoidalClosed.uncurry_natural_left])

/-- The forward comparison is uncurrying after the inverse Yoneda equivalence. -/
@[simp]
theorem expObjIsoChosenExp_hom_app_apply (F G : Cᵒᵖ ⥤ Type (max (max w u) v))
    [Closed F] (Q : Cᵒᵖ) (x : ((ihom F).obj G).obj Q) :
    (expObjIsoChosenExp.{v, u, w} F G).hom.app Q x =
      MonoidalClosed.uncurry (CategoryTheory.uliftYonedaEquiv.{max w u}.symm x) := rfl

/-- The inverse comparison is the Yoneda equivalence after currying. -/
@[simp]
theorem expObjIsoChosenExp_inv_app_apply (F G : Cᵒᵖ ⥤ Type (max (max w u) v))
    [Closed F] (Q : Cᵒᵖ) (h : (chosenExp.{v, u, w} F G).obj Q) :
    (expObjIsoChosenExp.{v, u, w} F G).inv.app Q h =
      CategoryTheory.uliftYonedaEquiv.{max w u} (MonoidalClosed.curry h) := rfl

/-- The comparison commutes with restriction along any map of test objects. -/
theorem expObjIsoChosenExp_hom_naturality_apply
    (F G : Cᵒᵖ ⥤ Type (max (max w u) v)) [Closed F]
    {Q R : Cᵒᵖ} (f : Q ⟶ R) (x : ((ihom F).obj G).obj Q) :
    (expObjIsoChosenExp.{v, u, w} F G).hom.app R (((ihom F).obj G).map f x) =
      (F ◁ CategoryTheory.uliftYoneda.{max w u}.map f.unop) ≫
        (expObjIsoChosenExp.{v, u, w} F G).hom.app Q x := by
  rw [expObjIsoChosenExp_hom_app_apply.{v, u, w},
    expObjIsoChosenExp_hom_app_apply.{v, u, w},
    CategoryTheory.uliftYonedaEquiv_symm_map, MonoidalClosed.uncurry_natural_left]

end CategoryTheory.Functor
