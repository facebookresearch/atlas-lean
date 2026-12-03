/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.FixedPointsReflective
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Fixed objects of an adjunction with a fully faithful right adjoint

Let `q : F ⊣ G` be an adjunction with `F : C ⥤ D` and `G : D ⥤ C`. If `F` preserves limits of a
shape `J` (or finite products), then so does `q.toMonad.toFunctor = F ⋙ G`, because `G` is a right
adjoint. With the results on `Monad.FixedPoints`, this gives the product and exponential
statements about the objects fixed by `q.toMonad`.

Now let `G` be fully faithful. Then the multiplication of `q.toMonad` is invertible, an object is
fixed by `q.toMonad` exactly when it lies in the essential image of `G`, and `D` is equivalent to
`q.toMonad.FixedPoints`. The equivalence is Mathlib's `equivEssImageOfReflective` for `G`,
transported along that equality of properties: its functor sends `A` to the fixed object
`G.obj A`, its inverse sends `X` to `F.obj X.obj`, its unit at `A` is `inv (q.counit.app A)` and its
counit at `X` has carrier `inv (q.unit.app X.obj)`. The reflection
`q.toMonad.fixedPointsAdjunction` has unit `q.unit`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Adjunction

universe w w' v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C}
  (q : F ⊣ G)

/-- If `F` preserves limits of shape `J`, then so does `q.toMonad.toFunctor`, which is `F ⋙ G`. -/
instance toMonad_preservesLimitsOfShape (J : Type w) [Category.{w'} J]
    [PreservesLimitsOfShape J F] : PreservesLimitsOfShape J q.toMonad.toFunctor :=
  have : PreservesLimitsOfShape J G := q.rightAdjoint_preservesLimits.preservesLimitsOfShape
  inferInstanceAs (PreservesLimitsOfShape J (F ⋙ G))

/-- If `F` preserves finite products, then so does `q.toMonad.toFunctor`, which is `F ⋙ G`. -/
instance toMonad_preservesFiniteProducts [PreservesFiniteProducts F] :
    PreservesFiniteProducts q.toMonad.toFunctor where
  preserves _ := inferInstance

/-- For every object `X` fixed by `q.toMonad`, the unit `q.unit.app X.obj` is invertible. -/
instance isIso_unit_app_fixedPoints_obj (X : q.toMonad.FixedPoints) : IsIso (q.unit.app X.obj) :=
  X.property

variable [G.Full] [G.Faithful]

/-- If `G` is fully faithful, the multiplication of `q.toMonad`, whose component at `X` is
`G.map (q.counit.app (F.obj X))`, is invertible. -/
instance toMonad_μ_isIso : IsIso q.toMonad.μ := by
  change IsIso (Functor.whiskerRight (Functor.whiskerLeft F q.counit) G)
  infer_instance

/-- If `G` is fully faithful, an object `X` is fixed by `q.toMonad`, that is, `q.unit.app X` is
invertible, exactly when `X` lies in the essential image of `G`. -/
theorem toMonad_fixedPointProperty_eq_essImage : q.toMonad.fixedPointProperty = G.essImage :=
  funext fun _ ↦ propext q.isIso_unit_app_iff_mem_essImage

/-- If `G` is fully faithful, `D` is equivalent to the objects fixed by `q.toMonad`. The functor
sends `A` to the fixed object `G.obj A` and `f` to `G.map f`; the inverse sends `X` to `F.obj X.obj`
and `g` to `F.map g.hom`; the unit at `A` is `inv (q.counit.app A)`; the counit at `X` has carrier
`inv (q.unit.app X.obj)`. -/
def fixedPointsEquivalence : D ≌ q.toMonad.FixedPoints :=
  letI : Reflective G := { L := F, adj := q }
  (equivEssImageOfReflective (i := G)).trans
    (ObjectProperty.fullSubcategoryCongr q.toMonad_fixedPointProperty_eq_essImage.symm)

/-- The functor of `q.fixedPointsEquivalence` sends `A` to the fixed object with carrier
`G.obj A`. -/
@[simp]
theorem fixedPointsEquivalence_functor_obj_obj (A : D) :
    (q.fixedPointsEquivalence.functor.obj A).obj = G.obj A :=
  rfl

/-- The functor of `q.fixedPointsEquivalence` sends `f` to the morphism with carrier `G.map f`. -/
@[simp]
theorem fixedPointsEquivalence_functor_map_hom {A B : D} (f : A ⟶ B) :
    (q.fixedPointsEquivalence.functor.map f).hom = G.map f :=
  rfl

/-- The inverse of `q.fixedPointsEquivalence` sends a fixed object `X` to `F.obj X.obj`. -/
@[simp]
theorem fixedPointsEquivalence_inverse_obj (X : q.toMonad.FixedPoints) :
    q.fixedPointsEquivalence.inverse.obj X = F.obj X.obj :=
  rfl

/-- The inverse of `q.fixedPointsEquivalence` sends `g` to `F.map g.hom`. -/
@[simp]
theorem fixedPointsEquivalence_inverse_map {X Y : q.toMonad.FixedPoints} (g : X ⟶ Y) :
    q.fixedPointsEquivalence.inverse.map g = F.map g.hom :=
  rfl

/-- The unit of `q.fixedPointsEquivalence` at `A` is `inv (q.counit.app A)`. -/
@[simp]
theorem fixedPointsEquivalence_unitIso_hom_app (A : D) :
    q.fixedPointsEquivalence.unitIso.hom.app A = inv (q.counit.app A) := by
  dsimp [fixedPointsEquivalence, equivEssImageOfReflective, Equivalence.trans, reflectorAdjunction]
  simp only [Functor.map_id, Category.comp_id]
  exact NatIso.isIso_inv_app q.counit A

/-- The inverse of the unit of `q.fixedPointsEquivalence` at `A` is `q.counit.app A`. -/
@[simp]
theorem fixedPointsEquivalence_unitIso_inv_app (A : D) :
    q.fixedPointsEquivalence.unitIso.inv.app A = q.counit.app A := by
  dsimp [fixedPointsEquivalence, equivEssImageOfReflective, Equivalence.trans, reflectorAdjunction]
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

/-- The counit of `q.fixedPointsEquivalence` at `X` has carrier `inv (q.unit.app X.obj)`. -/
@[simp]
theorem fixedPointsEquivalence_counitIso_hom_app_hom (X : q.toMonad.FixedPoints) :
    (q.fixedPointsEquivalence.counitIso.hom.app X).hom = inv (q.unit.app X.obj) := by
  dsimp [fixedPointsEquivalence, equivEssImageOfReflective, Equivalence.trans, reflectorAdjunction]
  rw [← ObjectProperty.ι_map, Functor.map_preimage]
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- The inverse of the counit of `q.fixedPointsEquivalence` at `X` has carrier
`q.unit.app X.obj`. -/
@[simp]
theorem fixedPointsEquivalence_counitIso_inv_app_hom (X : q.toMonad.FixedPoints) :
    (q.fixedPointsEquivalence.counitIso.inv.app X).hom = q.unit.app X.obj := by
  dsimp [fixedPointsEquivalence, equivEssImageOfReflective, Equivalence.trans, reflectorAdjunction]
  rw [← ObjectProperty.ι_map, Functor.map_preimage]
  simp only [Category.id_comp, Category.comp_id]
  rfl

end CategoryTheory.Adjunction
