/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.MapInjectiveResolution
public import MathlibExt.Algebra.Homology.HomotopyCategory.CocycleMap
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact-functor maps on actual injective-model classes

An exact functor sends the augmentation of an injective resolution to a
quasi-isomorphism. A map from its image complex to a target injective
resolution consequently computes the native map on Ext. The formula uses
the literal mapped cocycle and the target-model map; injective objects
need not be preserved by the exact functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex.HomComplex

universe wC wD vC uC vD uD tC tD

namespace CategoryTheory.InjectiveResolution

section Normalization

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  [HasDerivedCategory.{tC} C] {X Y : C} (I : InjectiveResolution Y) {n : ℕ}

/-- The native resolution class is its actual cocycle followed by the
inverse of the genuine resolution augmentation. -/
theorem extEquivCohomologyClass_symm_mk_hom_normalized
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (I.extEquivCohomologyClass.symm (CohomologyClass.mk z)).hom =
      (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q).comp
        (ShiftedHom.mk₀ 0 rfl (inv (DerivedCategory.Q.map I.ι'))) (zero_add (n : ℤ)) := by
  have hnative := I.extEquivCohomologyClass_symm_mk_hom z
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, NatTrans.id_app,
    Iso.refl_inv, ShiftedHom.mk₀_id_comp] at hnative
  exact hnative.trans (congrArg
    (fun a : DerivedCategory.Q.obj I.cochainComplex ⟶
        (DerivedCategory.singleFunctor C 0).obj Y ↦
      (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q).comp
        (ShiftedHom.mk₀ 0 rfl a) (zero_add (n : ℤ)))
    (Category.comp_id (inv (DerivedCategory.Q.map I.ι'))))

end Normalization

section Precomp

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {X X' Y : C} (I : InjectiveResolution Y) {n : ℕ}

/-- Precomposing a native resolution class by a degree-zero Ext class
precomposes its literal cocycle by the corresponding single-complex map. -/
theorem mk₀_comp_extEquivCohomologyClass_symm_mk (g : X' ⟶ X)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (Ext.mk₀ g).comp (I.extEquivCohomologyClass.symm (CohomologyClass.mk z)) (zero_add n) =
      I.extEquivCohomologyClass.symm (CohomologyClass.mk
        (z.precomp ((CochainComplex.singleFunctor C 0).map g))) := by
  letI : HasDerivedCategory C := HasDerivedCategory.standard C
  have hraw : Cocycle.equivHomShift.symm
      (z.precomp ((CochainComplex.singleFunctor C 0).map g)) =
        (ShiftedHom.mk₀ 0 rfl ((CochainComplex.singleFunctor C 0).map g)).comp
          (Cocycle.equivHomShift.symm z) (add_zero (n : ℤ)) := by
    simp only [Cocycle.equivHomShift_symm_precomp, ShiftedHom.mk₀_comp]
  apply Ext.ext
  rw [Ext.comp_hom, Ext.mk₀_hom,
    I.extEquivCohomologyClass_symm_mk_hom_normalized,
    I.extEquivCohomologyClass_symm_mk_hom_normalized, hraw,
    ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc]
  exact congrArg
    (fun a : (DerivedCategory.singleFunctor C 0).obj X' ⟶
        (DerivedCategory.singleFunctor C 0).obj X ↦
      a ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q ≫
        (inv (DerivedCategory.Q.map I.ι'))⟦(n : ℤ)⟧')
    (DerivedCategory.Q_map_single_map C 0 g).symm

end Precomp

section Map

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [HasExt.{wC} C] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y))
  (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
    J.cochainComplex)
  (h : Homotopy
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫ q)
    ((F.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι'))
  {n : ℕ}

include h in
/-- Mapping an actual resolution cocycle and then using the actual
target-model map computes the native exact-functor map on Ext. The two
Ext universes remain independent of the two Hom universes. The supplied
homotopy identifies the two augmentation maps. -/
theorem mapExactFunctor_extEquivCohomologyClass_symm_mk
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (I.extEquivCohomologyClass.symm (CohomologyClass.mk z)).mapExactFunctor F =
      J.extEquivCohomologyClass.symm (CohomologyClass.mk
        (((z.map F).precomp ((F.mapCochainComplexSingleFunctor 0).inv.app X)).postcomp q)) := by
  letI : HasDerivedCategory C := HasDerivedCategory.standard C
  letI : HasDerivedCategory D := HasDerivedCategory.standard D
  let k := ShiftedHom.map (Cocycle.equivHomShift.symm z)
    (F.mapHomologicalComplex (ComplexShape.up ℤ))
  have hmiddle :
      (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q).map
          F.mapDerivedCategory =
        F.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 0).obj X) ≫
          (k.map DerivedCategory.Q ≫
            (F.mapDerivedCategoryFactors.inv.app I.cochainComplex)⟦(n : ℤ)⟧') := by
    simpa only [k, ShiftedHom.comp_map, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] using
      (ShiftedHom.map_naturality_2
        (Cocycle.equivHomShift.symm z) F.mapDerivedCategoryFactors).symm
  have hraw : Cocycle.equivHomShift.symm
      (((z.map F).precomp ((F.mapCochainComplexSingleFunctor 0).inv.app X)).postcomp q) =
        (ShiftedHom.mk₀ 0 rfl ((F.mapCochainComplexSingleFunctor 0).inv.app X)).comp
          (k.comp (ShiftedHom.mk₀ 0 rfl q) (zero_add (n : ℤ))) (add_zero (n : ℤ)) := by
    simp only [k, Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp,
      Cocycle.equivHomShift_symm_map, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
      Category.assoc]
  apply Ext.ext
  rw [Ext.mapExactFunctor_hom,
    I.extEquivCohomologyClass_symm_mk_hom_normalized,
    J.extEquivCohomologyClass_symm_mk_hom_normalized, hraw,
    ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  simp only [ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  rw [ShiftedHom.comp_mk₀, hmiddle]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    Category.assoc, ← Functor.map_comp]
  rw [F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app_assoc,
    F.mapInjectiveResolution_inverse_augmentation I J q h] <;>
    simp only [Functor.map_comp, Category.assoc]

end Map

end CategoryTheory.InjectiveResolution
