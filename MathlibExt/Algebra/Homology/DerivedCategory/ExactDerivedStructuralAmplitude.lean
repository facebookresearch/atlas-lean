/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.StructuralCohomologicalAmplitude
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Structural amplitude of the actual exact derived functor

An additive homology-preserving functor induces the native exact functor
on derived categories. Native cochain homology comparisons transfer both
cohomological bounds, and the native localization factorization transfers
them to every derived object. Its structural amplitude is [0,0]; no
truncation interchange or injective-preservation hypothesis is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- The actual cochain image retains a cohomological lower bound. -/
theorem mapCochain_isGE (K : CochainComplex C ℤ) (a : ℤ) [K.IsGE a] :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).IsGE a := by
  rw [CochainComplex.isGE_iff]
  intro q hq
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (F.map_isZero (K.isZero_of_isGE a q hq)).of_iso
    ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) q F).app K)

/-- The actual cochain image retains a cohomological upper bound. -/
theorem mapCochain_isLE (K : CochainComplex C ℤ) (b : ℤ) [K.IsLE b] :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).IsLE b := by
  rw [CochainComplex.isLE_iff]
  intro q hq
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (F.map_isZero (K.isZero_of_isLE b q hq)).of_iso
    ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) q F).app K)

/-- Native derived localization transfers the actual lower bound without choosing a new engine. -/
theorem mapDerivedCategory_isGE (K : DerivedCategory C) (a : ℤ) [K.IsGE a] :
    (F.mapDerivedCategory.obj K).IsGE a := by
  let A := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  letI : A.IsGE a := by
    rw [← DerivedCategory.isGE_Q_obj_iff]
    exact DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  letI := F.mapCochain_isGE A a
  letI : (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj A)).IsGE a := inferInstance
  letI : (F.mapDerivedCategory.obj (DerivedCategory.Q.obj A)).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso (F.mapDerivedCategoryFactors.app A).symm a
  exact DerivedCategory.TStructure.t.isGE_of_iso (F.mapDerivedCategory.mapIso e) a

/-- The same native factorization transfers the actual upper bound. -/
theorem mapDerivedCategory_isLE (K : DerivedCategory C) (b : ℤ) [K.IsLE b] :
    (F.mapDerivedCategory.obj K).IsLE b := by
  let A := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  letI : A.IsLE b := by
    rw [← DerivedCategory.isLE_Q_obj_iff]
    exact DerivedCategory.TStructure.t.isLE_of_iso e.symm b
  letI := F.mapCochain_isLE A b
  letI : (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj A)).IsLE b := inferInstance
  letI : (F.mapDerivedCategory.obj (DerivedCategory.Q.obj A)).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso (F.mapDerivedCategoryFactors.app A).symm b
  exact DerivedCategory.TStructure.t.isLE_of_iso (F.mapDerivedCategory.mapIso e) b

/-- The actual native exact derived functor has structural amplitude [0,0]. -/
instance mapDerivedCategory_structuralAmplitude :
    DerivedCategory.StructuralAmplitude F.mapDerivedCategory 0 0 where
  isGE_obj K a := by simpa using F.mapDerivedCategory_isGE K a
  isLE_obj K b := by simpa using F.mapDerivedCategory_isLE K b

end CategoryTheory.Functor
