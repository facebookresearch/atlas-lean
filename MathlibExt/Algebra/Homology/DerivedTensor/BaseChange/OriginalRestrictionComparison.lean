/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.OriginalScalarViews

/-!
# Faithfulness of the original scalar restriction view

The native lifted ring map represents the original f exactly: down after f.ulift after up
is f. Native scalar-restriction composition identifies the coefficient view through the
common scalar rings with the actual original restriction functor. Applying the complex
functors and exact native localization proves the same comparison on the full derived
categories, with independent original ring and coefficient worlds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.DerivedTensor.BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The actual original restriction agrees with the scalar-lift route on modules, by native
ring-equivalence and ring-homomorphism composition comparisons. -/
def originalRestrictionModuleIso (f : R →+* S) :
    ModuleCat.restrictScalars.{max u v w} f ≅
      ModuleCat.restrictScalars
          (ULift.ringEquiv : LiftedTarget.{u, v, w} (S := S) ≃+* S).toRingHom ⋙
        ModuleCat.restrictScalars (commonScalarHom.{u, v, w} f) ⋙
          ModuleCat.restrictScalars
            (ULift.ringEquiv : LiftedSource.{u, v, w} (R := R) ≃+* R).symm.toRingHom := by
  let a := (ULift.ringEquiv : LiftedSource.{u, v, w} (R := R) ≃+* R).symm.toRingHom
  let b := commonScalarHom.{u, v, w} f
  let c := (ULift.ringEquiv : LiftedTarget.{u, v, w} (S := S) ≃+* S).toRingHom
  have hf : (c.comp b).comp a = f := by ext r; rfl
  exact (ModuleCat.restrictScalarsCongr hf).symm ≪≫
    ModuleCat.restrictScalarsComp a (c.comp b) ≪≫
    Functor.isoWhiskerRight (ModuleCat.restrictScalarsComp b c) (ModuleCat.restrictScalars a) ≪≫
    Functor.associator _ _ _

/-- The module comparison retains the actual coefficient map in every original cochain degree. -/
def originalRestrictionComplexIso (f : R →+* S) :
    restrictComplexFunctor.{u, v, w} f ≅
      (ModuleCat.restrictScalars
          (ULift.ringEquiv : LiftedTarget.{u, v, w} (S := S) ≃+* S).toRingHom).
            mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        restriction (commonScalarHom.{u, v, w} f) ⋙
          (ModuleCat.restrictScalars
            (ULift.ringEquiv : LiftedSource.{u, v, w} (R := R) ≃+* R).symm.toRingHom).
              mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun L => HomologicalComplex.Hom.isoOfComponents
      (fun i => (originalRestrictionModuleIso.{u, v, w} f).app (L.X i))
      (fun i j _ => (originalRestrictionModuleIso.{u, v, w} f).hom.naturality (L.d i j)))
    (fun {L L'} p => by
      ext i
      exact (originalRestrictionModuleIso.{u, v, w} f).hom.naturality (p.f i))

variable [HasDerivedCategory (ModuleCat.{max u v w} R)]
  [HasDerivedCategory (ModuleCat.{max u v w} S)]
  [HasDerivedCategory (ModuleCat.{max u v w} (LiftedSource.{u, v, w} (R := R)))]
  [HasDerivedCategory (ModuleCat.{max u v w} (LiftedTarget.{u, v, w} (S := S)))]

/-- The original full-derived exact restriction is naturally the actual common-scalar route.
This proves that the generic base-change coefficient view retains the original f. -/
def originalDerivedRestrictionIso (f : R →+* S) :
    scalarDerivedRestriction.{u, v, w} f ≅ genericDerivedRestriction.{u, v, w} f := by
  let a := (ULift.ringEquiv : LiftedSource.{u, v, w} (R := R) ≃+* R).symm.toRingHom
  let b := commonScalarHom.{u, v, w} f
  let c := (ULift.ringEquiv : LiftedTarget.{u, v, w} (S := S) ≃+* S).toRingHom
  let A := restrictComplexFunctor.{u, v, w} f ⋙ DerivedCategory.Q
  let B := (ModuleCat.restrictScalars c).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    restriction b ⋙ (ModuleCat.restrictScalars a).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q
  let G := genericDerivedRestriction.{u, v, w} f
  letI : Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{max u v w} S))
      (HomologicalComplex.quasiIso (ModuleCat.{max u v w} S) (ComplexShape.up ℤ)) B G :=
    ⟨Functor.isoWhiskerRight
        (scalarDerivedRestrictionComputation.{max u v w, v, 0} c)
        (derivedRestriction b ⋙ sourceDerivedOriginal.{u, v, w} (R := R)) ≪≫
      Functor.isoWhiskerLeft
        ((ModuleCat.restrictScalars c).mapHomologicalComplex (ComplexShape.up ℤ))
        (Functor.isoWhiskerRight (derivedRestrictionComputation b)
            (sourceDerivedOriginal.{u, v, w} (R := R)) ≪≫
          Functor.isoWhiskerLeft (restriction b)
            (scalarDerivedRestrictionComputation.{u, max u v w, 0} a))⟩
  exact Localization.liftNatIso (DerivedCategory.Q (C := ModuleCat.{max u v w} S))
    (HomologicalComplex.quasiIso (ModuleCat.{max u v w} S) (ComplexShape.up ℤ)) A B _ G
    (Functor.isoWhiskerRight (originalRestrictionComplexIso.{u, v, w} f) DerivedCategory.Q)

end ModuleCat.DerivedTensor.BaseChange
