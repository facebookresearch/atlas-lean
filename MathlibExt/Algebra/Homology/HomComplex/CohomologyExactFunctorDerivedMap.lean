/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyAdditiveFunctorMap
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Actual derived readers of additive and exact functor cohomology maps

The existing native cochain functor map retains the original shifted
morphism of a cocycle through the native cochain shift isomorphism.
For an exact additive functor, the native derived-category factorization
then gives the actual shifted reader of the mapped cohomology class.

The source and target derived universes remain independent. No
projective/injective preservation or model-comparison hypothesis is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CochainComplex.HomComplex

universe u v u' v' t t'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (K L : CochainComplex C ℤ) (n : ℤ)

/-- Native additive functor mapping retains the original cocycle shifted morphism. -/
theorem Cocycle.equivHomShift_symm_mapAdditiveFunctor (z : Cocycle K L n) :
    Cocycle.equivHomShift.symm (Cocycle.mapAdditiveFunctor F K L n z) =
      (Cocycle.equivHomShift.symm z).map (F.mapHomologicalComplex (.up ℤ)) := by
  change Cocycle.equivHomShift.symm (Cocycle.mapAdditiveFunctor F K L n z) =
    (F.mapHomologicalComplex (.up ℤ)).map (Cocycle.equivHomShift.symm z) ≫
      (F.mapCochainComplexShiftIso n).hom.app L
  ext i
  simp [Cocycle.equivHomShift_symm_apply, Cocycle.homOf, Cocycle.rightShift,
    Cochain.rightShift, Cochain.map, Cocycle.mapAdditiveFunctor,
    Functor.mapCochainComplexShiftIso, CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq]

namespace CohomologyClass

variable [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  [CategoryTheory.Limits.PreservesFiniteLimits F]
  [CategoryTheory.Limits.PreservesFiniteColimits F]

/-- The actual native derived factorization reads the mapped original cohomology class. -/
theorem toShiftedHom_mapAdditiveFunctor (z : CohomologyClass K L n) :
    (mapAdditiveFunctor F K L n z).toShiftedHom =
      F.mapDerivedCategoryFactors.inv.app K ≫ z.toShiftedHom.map F.mapDerivedCategory ≫
        (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧' := by
  obtain ⟨z, rfl⟩ := z.mk_surjective
  simp only [mapAdditiveFunctor_mk, toShiftedHom_mk]
  rw [Cocycle.equivHomShift_symm_mapAdditiveFunctor]
  have hs := ShiftedHom.map_naturality_1
    (Cocycle.equivHomShift.symm z) F.mapDerivedCategoryFactors
  simpa only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.comp_map] using hs.symm

end CohomologyClass

end CochainComplex.HomComplex
