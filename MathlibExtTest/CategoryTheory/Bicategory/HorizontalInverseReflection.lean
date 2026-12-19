/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import MathlibExt.CategoryTheory.Bicategory.HorizontalInverseReflection
import Mathlib.CategoryTheory.Category.Cat

/-!
A consumer in the native bicategory `Cat`. The source is an arbitrary category
equivalence, rather than a strict isomorphism of categories. The 2-cell is the
native functor unitor. Its actual horizontal inverse squares retain the given
category-equivalence unit and counit, and imply pointwise invertibility of the
original natural transformation.
-/

universe u v

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Bicategory.HorizontalInverseReflection

namespace HorizontalInverseReflectionTest

variable {C D : Type (u + 2)} [Category.{v + 1} C] [Category.{v + 1} D]

private def nativeCategoryEquivalenceData (e : C ≌ D) :
    EquivalenceData e.functor.toCatHom where
  inv := e.inverse.toCatHom
  unit := Cat.Hom.isoMk e.unitIso
  counit := Cat.Hom.isoMk e.counitIso

private def unitorIso (e : C ≌ D) :
    e.functor.toCatHom ≅ (𝟭 C ⋙ e.functor).toCatHom :=
  Cat.Hom.isoMk e.functor.leftUnitor.symm

private noncomputable def unitorHorizontalInverse (e : C ≌ D) :
    HorizontalInverseData (unitorIso e).hom :=
  HorizontalInverseData.ofIsIso (unitorIso e).hom (nativeCategoryEquivalenceData e)

private theorem actualUnitSquare (e : C ≌ D) :
    (unitorHorizontalInverse e).source.unit.hom ≫
      (((unitorIso e).hom ▷ (unitorHorizontalInverse e).source.inv) ≫
        ((𝟭 C ⋙ e.functor).toCatHom ◁ (unitorHorizontalInverse e).inv)) =
      (unitorHorizontalInverse e).target.unit.hom :=
  (unitorHorizontalInverse e).unit_square

private theorem actualCounitSquare (e : C ≌ D) :
    (((unitorHorizontalInverse e).inv ▷ e.functor.toCatHom) ≫
      ((unitorHorizontalInverse e).target.inv ◁ (unitorIso e).hom)) ≫
      (unitorHorizontalInverse e).target.counit.hom =
      (unitorHorizontalInverse e).source.counit.hom :=
  (unitorHorizontalInverse e).counit_square

/-- The native Cat wrappers and both horizontal factorizations give the
original component inverse in the functor category. -/
private theorem originalComponentIsIso (e : C ≌ D) (x : C) :
    IsIso ((unitorIso e).hom.toNatTrans.app x) := by
  let _ : IsIso (unitorIso e).hom := (unitorHorizontalInverse e).isIso
  let η := Cat.Hom.toNatIso (asIso (unitorIso e).hom)
  change IsIso (η.hom.app x)
  infer_instance

/-- Both native hom-category equivalences are available with the raised
object and morphism universes, without strict inverse functor equations. -/
private def homCategoryPostcomp (e : C ≌ D) :
    CategoryTheory.Equivalence
      (Cat.of C ⟶ Cat.of C) (Cat.of C ⟶ Cat.of D) :=
  postcompEquivalence (Cat.of C) (nativeCategoryEquivalenceData e).toEquivalence

private def homCategoryPrecomp (e : C ≌ D) :
    CategoryTheory.Equivalence
      (Cat.of D ⟶ Cat.of D) (Cat.of C ⟶ Cat.of D) :=
  precompEquivalence (nativeCategoryEquivalenceData e).toEquivalence (Cat.of D)

#print axioms CategoryTheory.Bicategory.HorizontalInverseReflection.horizontalInverse_iff_nativeEquivalences
#print axioms CategoryTheory.Bicategory.HorizontalInverseReflection.HorizontalInverseData.isIso

end HorizontalInverseReflectionTest
