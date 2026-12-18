/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SpecifiedLinearYonedaNaturality

/-!
# Actual single-cocycle classes in the existing linear Yoneda homology model

The original projective arrow of a native single cocycle gives an actual
kernel element of the existing linear Yoneda complex. Its native homology
class reads as the same Ext class under the existing homology isomorphism.

This construction descends additively through the original Hom-complex
coboundaries, without defining another equivalence. Actual source and
coefficient maps retain the two existing cohomology and homology models.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe r u v

variable (R : Type r) [CommRing R]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasExt.{v} C]
  {X X' Y Y' : C} (P : ProjectiveResolution X) (n : ℕ)

/-- The actual kernel and homology projection of the original native single-cocycle arrow. -/
def linearYonedaClassOfSingleCocycle
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    (P.linearYonedaComplex R Y).homology n :=
  ((P.linearYonedaHomologyDataExt R Y n).cyclesIso.inv ≫
    (P.linearYonedaComplex R Y).homologyπ n).hom
      (P.linearYonedaCocycleMk R Y n (singleCocycleArrow P n z)
        (singleCocycleArrow_closed P n z))

/-- The existing native homology comparison reads the original single-cocycle Ext class. -/
theorem linearYonedaClassOfSingleCocycle_read
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    (P.linearYonedaHomologyIsoExt R Y n).hom.hom
        (linearYonedaClassOfSingleCocycle R P n z) =
      P.extEquivCohomologyClass.symm (CohomologyClass.mk z) := by
  have h := ConcreteCategory.congr_hom (P.linearYonedaHomologyIsoExt_cycles R Y n)
    (P.linearYonedaCocycleMk R Y n (singleCocycleArrow P n z)
      (singleCocycleArrow_closed P n z))
  change (P.linearYonedaHomologyIsoExt R Y n).hom.hom
      (linearYonedaClassOfSingleCocycle R P n z) =
    P.extMk (singleCocycleArrow P n z) (n + 1) rfl (singleCocycleArrow_closed P n z) at h
  rw [extMk_singleCocycle_eq] at h
  exact h

/-- The original single-cocycle kernel construction preserves zero in actual homology. -/
theorem linearYonedaClassOfSingleCocycle_zero :
    linearYonedaClassOfSingleCocycle R P n
      (0 : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) = 0 := by
  apply (ModuleCat.mono_iff_injective (P.linearYonedaHomologyIsoExt R Y n).hom).1
    (by infer_instance)
  change (P.linearYonedaHomologyIsoExt R Y n).hom.hom
      (linearYonedaClassOfSingleCocycle R P n
        (0 : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ))) =
    (P.linearYonedaHomologyIsoExt R Y n).hom.hom 0
  calc
    _ = P.extEquivCohomologyClass.symm (CohomologyClass.mk
        (0 : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ))) :=
      linearYonedaClassOfSingleCocycle_read R P n _
    _ = 0 := by rw [CohomologyClass.mk_zero, extEquivCohomologyClass_symm_zero]
    _ = _ := ((P.linearYonedaHomologyIsoExt R Y n).hom.hom.map_zero).symm

/-- The actual original kernel construction is additive in the native single cocycle. -/
theorem linearYonedaClassOfSingleCocycle_add
    (z z' : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    linearYonedaClassOfSingleCocycle R P n (z + z') =
      linearYonedaClassOfSingleCocycle R P n z + linearYonedaClassOfSingleCocycle R P n z' := by
  apply (ModuleCat.mono_iff_injective (P.linearYonedaHomologyIsoExt R Y n).hom).1
    (by infer_instance)
  change (P.linearYonedaHomologyIsoExt R Y n).hom.hom
      (linearYonedaClassOfSingleCocycle R P n (z + z')) =
    (P.linearYonedaHomologyIsoExt R Y n).hom.hom
      (linearYonedaClassOfSingleCocycle R P n z + linearYonedaClassOfSingleCocycle R P n z')
  calc
    _ = P.extEquivCohomologyClass.symm (CohomologyClass.mk (z + z')) :=
      linearYonedaClassOfSingleCocycle_read R P n _
    _ = P.extEquivCohomologyClass.symm (CohomologyClass.mk z) +
        P.extEquivCohomologyClass.symm (CohomologyClass.mk z') := by
      rw [CohomologyClass.mk_add, extEquivCohomologyClass_symm_add]
    _ = (P.linearYonedaHomologyIsoExt R Y n).hom.hom
          (linearYonedaClassOfSingleCocycle R P n z) +
        (P.linearYonedaHomologyIsoExt R Y n).hom.hom
          (linearYonedaClassOfSingleCocycle R P n z') :=
      congrArg₂ (· + ·) (linearYonedaClassOfSingleCocycle_read R P n z).symm
        (linearYonedaClassOfSingleCocycle_read R P n z').symm
    _ = _ := ((P.linearYonedaHomologyIsoExt R Y n).hom.hom.map_add _ _).symm

/-- The actual native single-cocycle-to-homology construction as an additive map. -/
def linearYonedaClassOfSingleCocycleAddHom :
    Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) →+
      (P.linearYonedaComplex R Y).homology n where
  toFun := linearYonedaClassOfSingleCocycle R P n
  map_zero' := linearYonedaClassOfSingleCocycle_zero R P n
  map_add' := linearYonedaClassOfSingleCocycle_add R P n

/-- The actual kernel construction descends through the original Hom-complex coboundaries. -/
def cohomologyClassToLinearYonedaHomology :
    CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) →+
      (P.linearYonedaComplex R Y).homology n :=
  CohomologyClass.descAddMonoidHom (linearYonedaClassOfSingleCocycleAddHom R P n) (by
    intro z hz
    change linearYonedaClassOfSingleCocycle R P n z = 0
    apply (ModuleCat.mono_iff_injective (P.linearYonedaHomologyIsoExt R Y n).hom).1
      (by infer_instance)
    change (P.linearYonedaHomologyIsoExt R Y n).hom.hom
        (linearYonedaClassOfSingleCocycle R P n z) =
      (P.linearYonedaHomologyIsoExt R Y n).hom.hom 0
    have hz' : CohomologyClass.mk z = 0 := (CohomologyClass.mk_eq_zero_iff z).2 hz
    calc
      _ = P.extEquivCohomologyClass.symm (CohomologyClass.mk z) :=
        linearYonedaClassOfSingleCocycle_read R P n z
      _ = 0 := by rw [hz', extEquivCohomologyClass_symm_zero]
      _ = _ := ((P.linearYonedaHomologyIsoExt R Y n).hom.hom.map_zero).symm)

/-- Original native representatives give the same actual linear Yoneda homology class. -/
@[simp]
theorem cohomologyClassToLinearYonedaHomology_mk
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    cohomologyClassToLinearYonedaHomology R P n (CohomologyClass.mk z) =
      linearYonedaClassOfSingleCocycle R P n z := rfl

/-- The two native/Main model readers retain exactly the same original Ext class. -/
theorem cohomologyClassToLinearYonedaHomology_read
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    (P.linearYonedaHomologyIsoExt R Y n).hom.hom
        (cohomologyClassToLinearYonedaHomology R P n x) = P.extEquivCohomologyClass.symm x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  exact linearYonedaClassOfSingleCocycle_read R P n z

/-- The actual specified-source homology map retains the original cohomology pullback. -/
theorem cohomologyClassToLinearYonedaHomology_source (Q : ProjectiveResolution X')
    {f : X ⟶ X'} (φ : Hom P Q f)
    (x : CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    (HomologicalComplex.homologyMap (linearYonedaSourceMap R P Q φ Y) n).hom
        (cohomologyClassToLinearYonedaHomology R Q n x) =
      cohomologyClassToLinearYonedaHomology R P n (CohomologyClass.precompMap φ.hom' x) := by
  apply (ModuleCat.mono_iff_injective (P.linearYonedaHomologyIsoExt R Y n).hom).1
    (by infer_instance)
  rw [cohomologyClassToLinearYonedaHomology_read, extEquivCohomologyClass_symm_precomp]
  have h := ConcreteCategory.congr_hom (linearYonedaHomologyIsoExt_source R P Q φ Y n)
    (cohomologyClassToLinearYonedaHomology R Q n x)
  change (P.linearYonedaHomologyIsoExt R Y n).hom.hom
      ((HomologicalComplex.homologyMap (linearYonedaSourceMap R P Q φ Y) n).hom
        (cohomologyClassToLinearYonedaHomology R Q n x)) =
    (Ext.mk₀ f).comp ((Q.linearYonedaHomologyIsoExt R Y n).hom.hom
      (cohomologyClassToLinearYonedaHomology R Q n x)) (zero_add n) at h
  rw [cohomologyClassToLinearYonedaHomology_read] at h
  exact h

/-- The existing coefficient homology map retains the original cohomology postcomposition. -/
theorem cohomologyClassToLinearYonedaHomology_coefficient (g : Y ⟶ Y')
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    (HomologicalComplex.homologyMap (P.linearYonedaCoefficientMap R g) n).hom
        (cohomologyClassToLinearYonedaHomology R P n x) =
      cohomologyClassToLinearYonedaHomology R P n
        (CohomologyClass.postcompMap ((singleFunctor C 0).map g) x) := by
  apply (ModuleCat.mono_iff_injective (P.linearYonedaHomologyIsoExt R Y' n).hom).1
    (by infer_instance)
  rw [cohomologyClassToLinearYonedaHomology_read, extEquivCohomologyClass_symm_postcomp]
  have h := ConcreteCategory.congr_hom (P.linearYonedaHomologyIsoExt_naturality R g n)
    (cohomologyClassToLinearYonedaHomology R P n x)
  change (P.linearYonedaHomologyIsoExt R Y' n).hom.hom
      ((HomologicalComplex.homologyMap (P.linearYonedaCoefficientMap R g) n).hom
        (cohomologyClassToLinearYonedaHomology R P n x)) =
    ((P.linearYonedaHomologyIsoExt R Y n).hom.hom
      (cohomologyClassToLinearYonedaHomology R P n x)).comp (Ext.mk₀ g) (add_zero n) at h
  rw [cohomologyClassToLinearYonedaHomology_read] at h
  exact h

end CategoryTheory.ProjectiveResolution
