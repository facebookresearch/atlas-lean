/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.ReplacementFunctor
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Full-derived functors from actual arbitrary-unbounded source replacements

An actual objectwise K-projective/QI source family gives a functor on the full derived
category for every additive coefficient functor. Source replacement maps invert QIs
in the homotopy category before applying the coefficient functor. Thus no exactness of
the coefficient functor, preservation of all acyclic complexes, or proposed output
comparison is needed. Native localization constructs the functor and its computation.

The family is actual input data. This conditional model factory does not establish the
still-open existence of K-projective replacements for every arbitrary unbounded input.
For scalar extension, the separate exact-restriction argument also proves that each
extended source complex is genuinely K-projective.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u uD vD

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  (F : ModuleCat.{u} R ⥤ D) [F.Additive]

/-- Apply the actual additive coefficient functor in the homotopy category and localize. -/
def modelHomotopyValue : HomotopyCategory (ModuleCat.{u} R) (.up ℤ) ⥤ DerivedCategory D :=
  F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh

/-- Native quotient factorizations give a natural comparison with the actual mapped cochain complex. -/
def modelHomotopyValueIso :
    HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ) ⋙ modelHomotopyValue F ≅
      F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ))
    (F.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh).symm ≪≫
    Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)) DerivedCategory.Qh ≪≫
    Functor.associator (F.mapHomologicalComplex (.up ℤ))
      (HomotopyCategory.quotient D (.up ℤ)) DerivedCategory.Qh ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.quotientCompQhIso D)

/-- Native homotopy quotient factorization identifies the value with the actual mapped complex. -/
def modelHomotopyValueObjIso (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (modelHomotopyValue F).obj
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj K) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
  (modelHomotopyValueIso F).app K

/-- The actual source replacement, followed by additive coefficients and target localization. -/
def sourceModelValue (P : SourceModelFamily (R := R)) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory D :=
  sourceReplacementFunctor P ⋙ modelHomotopyValue F

/-- Source K-projective lifts invert every input QI before the possibly nonexact coefficient functor. -/
theorem sourceModelValue_inverts (P : SourceModelFamily (R := R)) :
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ)).IsInvertedBy
      (sourceModelValue F P) := by
  intro X Y f hf
  letI : QuasiIso f := hf
  letI := sourceReplacementFunctor_map_isIso P f
  change IsIso ((modelHomotopyValue F).map ((sourceReplacementFunctor P).map f))
  infer_instance

/-- Native localization constructs the full-derived coefficient functor from actual source models. -/
def sourceDerivedFunctor (P : SourceModelFamily (R := R)) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory D :=
  Localization.lift (sourceModelValue F P) (sourceModelValue_inverts F P) DerivedCategory.Q

instance sourceDerivedFunctor_lifting (P : SourceModelFamily (R := R)) :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
      (sourceModelValue F P) (sourceDerivedFunctor F P) :=
  Localization.liftingLift _ _ _

/-- The actual model computation is a natural isomorphism earned by localization. -/
def sourceDerivedComputation (P : SourceModelFamily (R := R)) :
    DerivedCategory.Q ⋙ sourceDerivedFunctor F P ≅ sourceModelValue F P :=
  Localization.fac (sourceModelValue F P) (sourceModelValue_inverts F P) DerivedCategory.Q

/-- Compute an arbitrary unbounded input by its actual source replacement complex. -/
def sourceDerivedComputationObj (P : SourceModelFamily (R := R))
    (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    (sourceDerivedFunctor F P).obj (DerivedCategory.Q.obj X) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj (P X).complex) :=
  (sourceDerivedComputation F P).app X ≪≫ modelHomotopyValueObjIso F (P X).complex

/-- Actual input maps are read by their uniquely characterized source homotopy lifts. -/
theorem sourceDerivedComputation_map (P : SourceModelFamily (R := R))
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) :
    (sourceDerivedFunctor F P).map (DerivedCategory.Q.map f) =
      (sourceDerivedComputation F P).hom.app X ≫
        (modelHomotopyValue F).map ((sourceReplacementFunctor P).map f) ≫
        (sourceDerivedComputation F P).inv.app Y := by
  apply (cancel_mono ((sourceDerivedComputation F P).hom.app Y)).1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (sourceDerivedComputation F P).hom.naturality f

private theorem sourceDerivedComputation_inverse (P : SourceModelFamily (R := R))
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (q : X ⟶ Y) [QuasiIso q] :
    (sourceDerivedFunctor F P).map (inv (DerivedCategory.Q.map q)) =
      (sourceDerivedComputation F P).hom.app Y ≫
        inv ((modelHomotopyValue F).map ((sourceReplacementFunctor P).map q)) ≫
        (sourceDerivedComputation F P).inv.app X := by
  letI := sourceReplacementFunctor_map_isIso P q
  apply (cancel_epi ((sourceDerivedFunctor F P).map (DerivedCategory.Q.map q))).1
  rw [← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id,
    sourceDerivedComputation_map F P q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, IsIso.hom_inv_id_assoc,
    Iso.hom_inv_id_app]

/-- A genuine source roof is computed by its actual replacement-lift roof, with no F-exactness premise. -/
theorem sourceDerivedComputation_roof (P : SourceModelFamily (R := R))
    {X A B : CochainComplex (ModuleCat.{u} R) ℤ} (q : X ⟶ A) [QuasiIso q] (f : X ⟶ B) :
    (sourceDerivedFunctor F P).map (inv (DerivedCategory.Q.map q) ≫ DerivedCategory.Q.map f) =
      (sourceDerivedComputation F P).hom.app A ≫
        inv ((modelHomotopyValue F).map ((sourceReplacementFunctor P).map q)) ≫
        (modelHomotopyValue F).map ((sourceReplacementFunctor P).map f) ≫
        (sourceDerivedComputation F P).inv.app B := by
  letI := sourceReplacementFunctor_map_isIso P q
  rw [Functor.map_comp, sourceDerivedComputation_inverse F P q,
    sourceDerivedComputation_map F P f]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- Arbitrary-unbounded scalar extension on the full derived category from actual source-model data. -/
def unboundedDerivedScalarExtension {S : Type u} [CommRing S]
    [HasDerivedCategory (ModuleCat.{u} S)] (f : R →+* S) (P : SourceModelFamily (R := R)) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S) := by
  letI := BaseChange.extendModules_additive.{u, u, 0} f
  exact sourceDerivedFunctor (BaseChange.extendModules.{u, u, 0} f) P

end ModuleCat.DerivedTensor.UnboundedScalar
