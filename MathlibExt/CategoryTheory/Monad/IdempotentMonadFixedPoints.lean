/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Adapted from the original `CategoryTheory/Monad/IdempotentMonadFixedPoints.lean`
formalization by toskua.
The source copyright and Apache 2.0 notice above are retained.
-/

module

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Eilenberg--Moore algebras of an idempotent monad as fixed points

For a monad whose multiplication is invertible, algebra structure is a property rather than
additional data: an object admits an algebra structure exactly when its unit is invertible, that
structure is unique, and every morphism between such objects is automatically an algebra morphism.
The construction of an algebra on a fixed object itself requires no idempotence hypothesis.

This file packages the resulting equivalence between the Eilenberg--Moore category and the full
subcategory of fixed objects. It is useful for treating modalities as honest reflective geometric
loci while retaining the algebra interface where its universal operations are useful.
-/

noncomputable section

open CategoryTheory

@[expose] public section

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C]

/-- The objects fixed by a monad: those on which the unit is invertible. -/
def fixedPointProperty (T : Monad C) : ObjectProperty C :=
  fun X ↦ IsIso (T.η.app X)

/-- The full subcategory of objects fixed by a monad. -/
abbrev FixedPoints (T : Monad C) := T.fixedPointProperty.FullSubcategory

/-- The inclusion of the fixed objects of a monad into the ambient category. -/
abbrev fixedPointInclusion (T : Monad C) : T.FixedPoints ⥤ C :=
  T.fixedPointProperty.ι

instance fixedPoint_unit_isIso (T : Monad C) (X : T.FixedPoints) :
    IsIso (T.η.app X.obj) := by
  exact X.property

variable (T : Monad C)

/-- An algebra action is the inverse of an invertible unit. -/
theorem Algebra.action_eq_inv_unit (A : T.Algebra) [IsIso (T.η.app A.A)] :
    A.a = inv (T.η.app A.A) := by
  exact @IsIso.eq_inv_of_hom_inv_id C _ _ _
    (T.η.app A.A) inferInstance A.a A.unit

/-- Every ambient morphism from an algebra whose unit is invertible is an algebra morphism. -/
noncomputable def Algebra.homMkOfUnitIsIso (A B : T.Algebra)
    [IsIso (T.η.app A.A)] (f : A.A ⟶ B.A) : A ⟶ B where
  f := f
  h := by
    apply (cancel_epi (T.η.app A.A)).1
    rw [← Category.assoc, ← T.η.naturality]
    have hleft : (f ≫ T.η.app B.A) ≫ B.a = f :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun z ↦ f ≫ z) B.unit).trans (Category.comp_id f))
    have hright : T.η.app A.A ≫ (A.a ≫ f) = f :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun z ↦ z ≫ f) A.unit).trans (Category.id_comp f))
    exact hleft.trans hright.symm

@[simp]
theorem Algebra.homMkOfUnitIsIso_f (A B : T.Algebra) [IsIso (T.η.app A.A)] (f : A.A ⟶ B.A) :
    (Algebra.homMkOfUnitIsIso T A B f).f = f :=
  rfl

/-- The canonical algebra structure on an object where the monad unit is invertible. -/
noncomputable abbrev fixedPointAlgebra (X : T.FixedPoints) : T.Algebra where
  A := X.obj
  a := inv (T.η.app X.obj)
  unit := IsIso.hom_inv_id _
  assoc := by
    apply (cancel_epi (T.map (T.η.app X.obj))).1
    calc
      T.map (T.η.app X.obj) ≫ (T.μ.app X.obj ≫ inv (T.η.app X.obj)) =
          inv (T.η.app X.obj) := by
        rw [← Category.assoc, T.right_unit X.obj]
        exact Category.id_comp _
      _ = T.map (T.η.app X.obj) ≫
          (T.map (inv (T.η.app X.obj)) ≫ inv (T.η.app X.obj)) := by
        rw [← Category.assoc, ← T.toFunctor.map_comp, IsIso.hom_inv_id,
          T.toFunctor.map_id]
        exact (Category.id_comp _).symm

/-- Regard fixed objects and their arbitrary ambient morphisms as canonical Eilenberg--Moore
algebras. -/
noncomputable def fixedPointsToAlgebra : T.FixedPoints ⥤ T.Algebra where
  obj := T.fixedPointAlgebra
  map f := Algebra.homMkOfUnitIsIso T _ _ f.hom
  map_id _ := Algebra.Hom.ext (by simp)
  map_comp _ _ := Algebra.Hom.ext (by simp)

section Idempotent

variable [IsIso T.μ]

/-- The unit is invertible on the carrier of every algebra of an idempotent monad. -/
instance Algebra.unit_isIso (A : T.Algebra) : IsIso (T.η.app A.A) := by
  rw [← T.isSplitMono_iff_isIso_unit A.A]
  exact IsSplitMono.mk' ⟨A.a, A.unit⟩

/-- The Eilenberg--Moore forgetful functor of an idempotent monad is full. -/
instance Algebra.forget_full : T.forget.Full where
  map_surjective {A B} f := ⟨Algebra.homMkOfUnitIsIso T A B f, rfl⟩

/-- Forget an Eilenberg--Moore algebra of an idempotent monad to its fixed carrier. -/
noncomputable def algebraToFixedPoints : T.Algebra ⥤ T.FixedPoints :=
  T.fixedPointProperty.lift T.forget (fun A => by
    change IsIso (T.η.app A.A)
    infer_instance)

instance algebraToFixedPoints_faithful : T.algebraToFixedPoints.Faithful :=
  by
    unfold algebraToFixedPoints
    infer_instance

instance algebraToFixedPoints_full : T.algebraToFixedPoints.Full :=
  by
    unfold algebraToFixedPoints
    infer_instance

instance algebraToFixedPoints_essSurj : T.algebraToFixedPoints.EssSurj where
  mem_essImage X :=
    ⟨T.fixedPointAlgebra X, ⟨T.fixedPointProperty.isoMk (Iso.refl X.obj)⟩⟩

noncomputable instance algebraToFixedPoints_isEquivalence :
    T.algebraToFixedPoints.IsEquivalence where

/-- For an idempotent monad, the Eilenberg--Moore category is equivalent to the full subcategory
of objects fixed by the unit. -/
noncomputable def algebraEquivalenceFixedPoints : T.Algebra ≌ T.FixedPoints :=
  T.algebraToFixedPoints.asEquivalence

end Idempotent

end CategoryTheory.Monad
