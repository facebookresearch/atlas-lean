/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Evaluation of chosen internal homs in a presheaf category

For any monoidal structure on presheaves valued in `Type (max (max w u) v)`, the presheaf
`chosenExp F G` sends `Q` to `F ⊗ y(Q) ⟶ G`, where `y` is the universe-lifted Yoneda
embedding. When `F` has a chosen internal hom (`Closed F`), that internal hom evaluated at `Q`
is naturally isomorphic to `chosenExp F G`. No closed structure is chosen for the whole
presheaf category. The category's object and morphism universes and `w` are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.Functor

universe v u w

variable {C : Type u} [Category.{v} C]
variable [MonoidalCategory (Cᵒᵖ ⥤ Type (max (max w u) v))]

/-- For a chosen monoidal tensor on presheaves valued in
`Type (max (max w u) v)`, the presheaf `chosenExp F G` sends a test object `Q`
to `(F ⊗ uliftYoneda.obj Q.unop ⟶ G)`. Restriction is precomposition with
`F ◁ uliftYoneda.map f.unop`. This definition does not require `Closed F`. -/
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

/-- For presheaves valued in `Type (max (max w u) v)` with a chosen monoidal
tensor and `Closed F`, the Yoneda lemma followed by the exponential adjunction
identifies `((ihom F).obj G).obj Q` with `(F ⊗ uliftYoneda.obj Q.unop ⟶ G)`.
The inverse applies the Yoneda equivalence after currying. -/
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

/-- For presheaves valued in `Type (max (max w u) v)` with a chosen monoidal
tensor and `Closed F`, the chosen internal hom `(ihom F).obj G` is naturally
isomorphic to `Q ↦ (F ⊗ uliftYoneda.obj Q.unop ⟶ G)`; restriction is
precomposition by `F ◁ uliftYoneda.map f.unop`. -/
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

/-- With `Closed F`, the comparison sends `x : ((ihom F).obj G).obj Q` to
`MonoidalClosed.uncurry (uliftYonedaEquiv.symm x)`. -/
@[simp]
theorem expObjIsoChosenExp_hom_app_apply (F G : Cᵒᵖ ⥤ Type (max (max w u) v))
    [Closed F] (Q : Cᵒᵖ) (x : ((ihom F).obj G).obj Q) :
    (expObjIsoChosenExp.{v, u, w} F G).hom.app Q x =
      MonoidalClosed.uncurry (CategoryTheory.uliftYonedaEquiv.{max w u}.symm x) := rfl

/-- With `Closed F`, the inverse comparison sends `h : F ⊗ uliftYoneda.obj Q.unop ⟶ G` to
`uliftYonedaEquiv (MonoidalClosed.curry h)`. -/
@[simp]
theorem expObjIsoChosenExp_inv_app_apply (F G : Cᵒᵖ ⥤ Type (max (max w u) v))
    [Closed F] (Q : Cᵒᵖ) (h : (chosenExp.{v, u, w} F G).obj Q) :
    (expObjIsoChosenExp.{v, u, w} F G).inv.app Q h =
      CategoryTheory.uliftYonedaEquiv.{max w u} (MonoidalClosed.curry h) := rfl

/-- With `Closed F`, for `f : Q ⟶ R` the comparison sends the restriction
`((ihom F).obj G).map f x` to `(F ◁ uliftYoneda.map f.unop) ≫` the comparison of `x`. -/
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
