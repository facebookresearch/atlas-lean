/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Internal Homs into the image of a right adjoint

Let `q : F ⊣ G` be an adjunction between Cartesian monoidal categories, with `F : C ⥤ D`, and let
`A : C` be an object such that `A` and `F.obj A` are closed and `prodComparison F A B` is invertible
for every `B : C`. Then there is a natural isomorphism

`q.rightInternalHomIso A : G ⋙ ihom A ≅ ihom (F.obj A) ⋙ G`,

with components `(A ⟹ G.obj Y) ≅ G.obj (F.obj A ⟹ Y)`. It is the conjugate, under the composite
adjunctions `tensorLeft A ⋙ F ⊣ G ⋙ ihom A` and `F ⋙ tensorLeft (F.obj A) ⊣ ihom (F.obj A) ⋙ G`,
of the inverse of the product comparison `tensorLeft A ⋙ F ≅ F ⋙ tensorLeft (F.obj A)`.

The forward component at `Y` is the `q`-transpose of the curry of
`inv (prodComparison F A (A ⟹ G.obj Y)) ≫ F.map ((ihom.ev A).app (G.obj Y)) ≫ q.counit.app Y`,
and the inverse component is the curry of the `q`-transpose of
`prodComparison F A (G.obj (F.obj A ⟹ Y)) ≫ F.obj A ◁ q.counit.app (F.obj A ⟹ Y) ≫
(ihom.ev (F.obj A)).app Y`. The isomorphism is natural in `A` with respect to `pre`.

No full faithfulness of `G` and no closedness of `C` or `D` beyond the named objects is assumed;
`C` and `D` have independent universes.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace CategoryTheory.Adjunction

universe v u v' u'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (q : F ⊣ G)

/-- For an adjunction `q : F ⊣ G` between Cartesian monoidal categories and `A : C` with `A` and
`F.obj A` closed and `prodComparison F A B` invertible for every `B`, the natural isomorphism
`G ⋙ ihom A ≅ ihom (F.obj A) ⋙ G`, with components `(A ⟹ G.obj Y) ≅ G.obj (F.obj A ⟹ Y)`. It is
the conjugate, under the adjunctions `(ihom.adjunction A).comp q` and
`q.comp (ihom.adjunction (F.obj A))`, of the inverse of the product comparison
`tensorLeft A ⋙ F ≅ F ⋙ tensorLeft (F.obj A)`. -/
def rightInternalHomIso (A : C) [Closed A] [Closed (F.obj A)]
    [∀ B, IsIso (prodComparison F A B)] : G ⋙ ihom A ≅ ihom (F.obj A) ⋙ G :=
  conjugateIsoEquiv ((ihom.adjunction A).comp q) (q.comp (ihom.adjunction (F.obj A)))
    (asIso (prodComparisonNatTrans F A)).symm

variable (A : C) [Closed A] [Closed (F.obj A)] [∀ B, IsIso (prodComparison F A B)]

/-- The forward component of `q.rightInternalHomIso A` at `Y` is the `q`-transpose of the curry of
`inv (prodComparison F A (A ⟹ G.obj Y)) ≫ F.map ((ihom.ev A).app (G.obj Y)) ≫ q.counit.app Y`. -/
theorem rightInternalHomIso_hom_app (Y : D) :
    (q.rightInternalHomIso A).hom.app Y =
      q.homEquiv ((ihom A).obj (G.obj Y)) ((ihom (F.obj A)).obj Y)
        (curry (inv (prodComparison F A ((ihom A).obj (G.obj Y))) ≫
          F.map ((ihom.ev A).app (G.obj Y)) ≫ q.counit.app Y)) := by
  rw [← Equiv.symm_apply_eq, Adjunction.homEquiv_counit]
  apply uncurry_injective
  have h := conjugateEquiv_counit ((ihom.adjunction A).comp q)
    (q.comp (ihom.adjunction (F.obj A))) (asIso (prodComparisonNatTrans F A)).symm.hom Y
  rw [uncurry_curry, uncurry_natural_left, uncurry_eq]
  simp only [Adjunction.comp_counit_app, ihom.ihom_adjunction_counit] at h
  simpa [rightInternalHomIso] using h

/-- The inverse component of `q.rightInternalHomIso A` at `Y` is the curry of the `q`-transpose of
`prodComparison F A (G.obj (F.obj A ⟹ Y)) ≫ F.obj A ◁ q.counit.app (F.obj A ⟹ Y) ≫
(ihom.ev (F.obj A)).app Y`. -/
theorem rightInternalHomIso_inv_app (Y : D) :
    (q.rightInternalHomIso A).inv.app Y =
      curry (q.homEquiv (A ⊗ G.obj ((ihom (F.obj A)).obj Y)) Y
        (prodComparison F A (G.obj ((ihom (F.obj A)).obj Y)) ≫
          F.obj A ◁ q.counit.app ((ihom (F.obj A)).obj Y) ≫ (ihom.ev (F.obj A)).app Y)) := by
  rw [eq_curry_iff, ← Equiv.symm_apply_eq, Adjunction.homEquiv_counit, uncurry_eq,
    Functor.map_comp, Category.assoc]
  have h := conjugateEquiv_counit (q.comp (ihom.adjunction (F.obj A)))
    ((ihom.adjunction A).comp q) (asIso (prodComparisonNatTrans F A)).hom Y
  simp only [Adjunction.comp_counit_app, ihom.ihom_adjunction_counit] at h
  simpa [rightInternalHomIso] using h

/-- `q.rightInternalHomIso` is natural in the closed object: for `f : A' ⟶ A`,
`(pre f).app (G.obj Y) ≫ (q.rightInternalHomIso A').hom.app Y` equals
`(q.rightInternalHomIso A).hom.app Y ≫ G.map ((pre (F.map f)).app Y)`. -/
@[reassoc]
theorem rightInternalHomIso_pre {A A' : C} [Closed A] [Closed A']
    [Closed (F.obj A)] [Closed (F.obj A')] [∀ B, IsIso (prodComparison F A B)]
    [∀ B, IsIso (prodComparison F A' B)] (f : A' ⟶ A) (Y : D) :
    (pre f).app (G.obj Y) ≫ (q.rightInternalHomIso A').hom.app Y =
      (q.rightInternalHomIso A).hom.app Y ≫ G.map ((pre (F.map f)).app Y) := by
  have hm :
      F.map (A' ◁ (pre f).app (G.obj Y)) ≫ F.map ((ihom.ev A').app (G.obj Y)) =
        F.map (f ▷ ((ihom A).obj (G.obj Y))) ≫ F.map ((ihom.ev A).app (G.obj Y)) := by
    rw [← F.map_comp, id_tensor_pre_app_comp_ev, F.map_comp]
  apply (q.homEquiv ((ihom A).obj (G.obj Y)) ((ihom (F.obj A')).obj Y)).symm.injective
  rw [rightInternalHomIso_hom_app, rightInternalHomIso_hom_app,
    q.homEquiv_naturality_left_symm, q.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_curry, uncurry_curry,
    ← prodComparison_inv_natural_whiskerLeft_assoc,
    ← Category.assoc (F.map (A' ◁ (pre f).app (G.obj Y))) (F.map ((ihom.ev A').app (G.obj Y)))
      (q.counit.app Y), hm,
    Category.assoc (F.map (f ▷ ((ihom A).obj (G.obj Y)))) (F.map ((ihom.ev A).app (G.obj Y)))
      (q.counit.app Y), prodComparison_inv_natural_whiskerRight_assoc]

end CategoryTheory.Adjunction
