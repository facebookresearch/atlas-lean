/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleHomologyShiftNormalization

/-!
# The original termwise-functor singleton charts respect shifts

For an additive functor, the native singleton comparison on cochain
complexes respects the original singleton shifts. Its retained-degree
component is the canonical coefficient identity; every other component
has zero target. This is the physical map used by the retained bounded
homotopy source chart.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The actual termwise singleton comparisons form the native shift
square, without any comparison or coefficient identity as a premise. -/
theorem mapSingle_shift_coherence (m a b : ℤ) (hab : m + a = b) (X : C) :
    ((F.mapHomologicalComplex (.up ℤ)).commShiftIso m).inv.app
        ((CochainComplex.singleFunctor C b).obj X) ≫
      (F.mapHomologicalComplex (.up ℤ)).map
        (((CochainComplex.singleFunctors C).shiftIso m a b hab).hom.app X) ≫
      (singleMapHomologicalComplex F (.up ℤ) a).hom.app X =
      ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X)⟦m⟧' ≫
        ((CochainComplex.singleFunctors D).shiftIso m a b hab).hom.app (F.obj X) := by
  ext i
  by_cases hi : i = a
  · subst i
    obtain rfl : b = a + m := by simpa only [add_comm] using hab.symm
    simp only [HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f',
      mapHomologicalComplex_commShiftIso_inv_app_f]
    simp [CochainComplex.singleFunctors, singleMapHomologicalComplex,
      HomologicalComplex.single, singleObjXSelf, singleObjXIsoOfEq, eqToHom_map]
  · exact (isZero_single_obj_X (.up ℤ) a (F.obj X) i hi).eq_of_tgt _ _

/-- The physical source reader of the original termwise singleton chart
has the same coefficient before and after the actual diagonal shift. -/
theorem mapSingle_homology_reader_shift (m a b : ℤ) (hab : m + a = b) (X : C) :
    let S := (CochainComplex.singleFunctors C).postcomp
      (F.mapHomologicalComplex (.up ℤ))
    homologyMap ((S.shiftIso m a b hab).inv.app X) a ≫
      ((homologyFunctor D (.up ℤ) 0).shiftIso m a b hab).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C b).obj X)) ≫
      homologyMap ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X) b ≫
      (singleObjHomologySelfIso (.up ℤ) b (F.obj X)).hom =
      homologyMap ((singleMapHomologicalComplex F (.up ℤ) a).hom.app X) a ≫
        (singleObjHomologySelfIso (.up ℤ) a (F.obj X)).hom := by
  dsimp only
  let S := (CochainComplex.singleFunctors C).postcomp
    (F.mapHomologicalComplex (.up ℤ))
  let H := homologyFunctor D (.up ℤ) 0
  have h : (S.shiftIso m a b hab).hom.app X ≫
      (singleMapHomologicalComplex F (.up ℤ) a).hom.app X =
      ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X)⟦m⟧' ≫
        ((CochainComplex.singleFunctors D).shiftIso m a b hab).hom.app (F.obj X) := by
    simpa only [S, SingleFunctors.postcomp_shiftIso_hom_app] using
      F.mapSingle_shift_coherence m a b hab X
  have hi : (S.shiftIso m a b hab).inv.app X ≫
      ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X)⟦m⟧' =
      (singleMapHomologicalComplex F (.up ℤ) a).hom.app X ≫
        ((CochainComplex.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X) := by
    apply (cancel_epi ((S.shiftIso m a b hab).hom.app X)).1
    simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Category.id_comp]
    rw [reassoc_of% h, Iso.hom_inv_id_app, Category.comp_id]
  change (H.shift a).map ((S.shiftIso m a b hab).inv.app X) ≫
    (H.shiftIso m a b hab).hom.app
      ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C b).obj X)) ≫
    (H.shift b).map ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X) ≫
    (singleObjHomologySelfIso (.up ℤ) b (F.obj X)).hom = _
  rw [← H.shiftIso_hom_naturality_assoc, ← (H.shift a).map_comp_assoc,
    hi, (H.shift a).map_comp_assoc, CochainComplex.singleHomologyShift_normalization]

end CategoryTheory.Functor
