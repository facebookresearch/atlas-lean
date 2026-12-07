/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusHorizontalTruncation
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalComparison

/-!
# Single-object comparisons under bounded-to-total derivation

Assume the source is Grothendieck abelian with enough injectives, the source and
target have derived categories, and F is additive. The Grothendieck hypothesis
supplies global K-injective resolutions for the total functor. Transport the
ordinary right-derived and shifted degree-zero single-object comparisons through
the bounded-to-total natural isomorphism.

Their maps and coefficient naturality retain the same single objects. The
single-object unit is the bounded coefficient-normalized unit followed by the
comparison. Its degree-zero composite with the ordinary comparison is the
augmentation to the ordinary degree-zero right-derived functor. The shifted
comparison uses this same unit normalization.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "R" => F.canonicalTotalRightDerivedOnPlus
local notation "P" => F.rightDerivedFunctorPlus
local notation "HP" => DerivedCategory.Plus.homologyFunctor D
local notation "HT" => DerivedCategory.homologyFunctor D
local notation "S" => DerivedCategory.Plus.singleFunctor C
local notation "δ" => F.rightDerivedFunctorPlusTotalCohomologyIso

/-- The bounded-to-total comparison identifies cohomology maps of every bounded map. -/
@[reassoc]
theorem canonicalTotalCohomologyMap_transport
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n : ℤ) :
    (HT n).map (R.map f) = (δ K n).inv ≫ (HP n).map (P.map f) ≫ (δ L n).hom := by
  have h : (HP n).map (P.map f) ≫ (δ L n).hom =
      (δ K n).hom ≫ (HT n).map (R.map f) :=
    F.rightDerivedFunctorPlusTotalCohomologyIso_naturality f n
  calc
    _ = (δ K n).inv ≫ ((δ K n).hom ≫ (HT n).map (R.map f)) := by
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = (δ K n).inv ≫ ((HP n).map (P.map f) ≫ (δ L n).hom) :=
      congrArg (fun a ↦ (δ K n).inv ≫ a) h.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- Ordinary right derivation of a sheaf computes the same total singleton cohomology. -/
def canonicalTotalSingleOrdinaryIso (n : ℕ) (A : C) :
    (HT (n : ℤ)).obj (R.obj ((S 0).obj A)) ≅ (F.rightDerived n).obj A :=
  (δ ((S 0).obj A) (n : ℤ)).symm ≪≫ (F.rightDerivedFunctorPlusSingleIso n).app A

/-- The ordinary singleton comparison retains the coefficient map. -/
@[reassoc]
theorem canonicalTotalSingleOrdinaryIso_naturality (n : ℕ) {A B : C} (f : A ⟶ B) :
    (HT (n : ℤ)).map (R.map ((S 0).map f)) ≫
        (F.canonicalTotalSingleOrdinaryIso n B).hom =
      (F.canonicalTotalSingleOrdinaryIso n A).hom ≫ (F.rightDerived n).map f := by
  rw [F.canonicalTotalCohomologyMap_transport]
  simp only [canonicalTotalSingleOrdinaryIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_assoc]
  have h := (F.rightDerivedFunctorPlusSingleIso n).hom.naturality f
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (fun a ↦ (δ ((S 0).obj A) (n : ℤ)).inv ≫ a) h

/-- The original single-object unit, now with canonical total cohomology as target. -/
def canonicalTotalSingleUnit (n : ℤ) (A : C) :
    F.obj A ⟶ (HT n).obj (R.obj ((S n).obj A)) :=
  (F.rightDerivedFunctorPlusSingleUnit n).app A ≫ (δ ((S n).obj A) n).hom

/-- The single-object unit is natural in every coefficient morphism. -/
@[reassoc]
theorem canonicalTotalSingleUnit_naturality (n : ℤ) {A B : C} (f : A ⟶ B) :
    F.map f ≫ F.canonicalTotalSingleUnit n B =
      F.canonicalTotalSingleUnit n A ≫ (HT n).map (R.map ((S n).map f)) := by
  have hu := (F.rightDerivedFunctorPlusSingleUnit n).naturality f
  have hδ := F.rightDerivedFunctorPlusTotalCohomologyIso_naturality ((S n).map f) n
  dsimp only [canonicalTotalSingleUnit]
  rw [← Category.assoc]
  simp only [Functor.comp_map] at hu
  rw [hu, Category.assoc, hδ, ← Category.assoc]

/-- The total degree-zero singleton unit retains the ordinary augmentation. -/
@[reassoc]
theorem canonicalTotalSingleUnit_zero_comp_ordinaryIso (A : C) :
    F.canonicalTotalSingleUnit 0 A ≫ (F.canonicalTotalSingleOrdinaryIso 0 A).hom =
      F.toRightDerivedZero.app A := by
  have h := congrArg (fun η ↦ η.app A)
    F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero
  simpa only [canonicalTotalSingleUnit, canonicalTotalSingleOrdinaryIso,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_assoc] using h

/-- The derived-single target chart, transported through the same bounded-to-total comparison. -/
def canonicalTotalSingleUnitZeroTargetIso (A : C) :
    (HT 0).obj (R.obj (DerivedCategory.Plus.Qh.obj
      ((HomotopyCategory.Plus.singleFunctor C 0).obj A))) ≅
      (HT 0).obj (R.obj ((S 0).obj A)) :=
  (δ (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) 0).symm ≪≫
    (F.rightDerivedFunctorPlusSingleUnitZeroTargetIso).app A ≪≫ (δ ((S 0).obj A) 0)

/-- The same coefficient source chart and canonical total unit give the singleton unit. -/
theorem canonicalTotalSingleUnit_zero_actualUnit (A : C) :
    F.canonicalTotalSingleUnit 0 A =
      (F.rightDerivedFunctorPlusSingleUnitZeroSourceIso).inv.app A ≫
        (HT 0).map ((HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C
          (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).app
            ((HomotopyCategory.Plus.singleFunctor C 0).obj A).obj) ≫
        (F.canonicalTotalSingleUnitZeroTargetIso A).hom := by
  let I := (HomotopyCategory.Plus.singleFunctor C 0).obj A
  have hu := congrArg (HT 0).map (F.rightDerivedFunctorPlusTotalIso_nativeUnith I)
  have h : (HP 0).map (F.rightDerivedFunctorPlusUnith.app I) ≫
      (δ (DerivedCategory.Plus.Qh.obj I) 0).hom =
      (HT 0).map ((HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C
        (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).app I.obj) := by
    simpa only [Functor.map_comp, rightDerivedFunctorPlusTotalCohomologyIso,
      Functor.mapIso_hom, DerivedCategory.Plus.homologyFunctor, Functor.comp_map] using hu
  dsimp only [canonicalTotalSingleUnit, rightDerivedFunctorPlusSingleUnit,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  change ((F.rightDerivedFunctorPlusSingleUnitZeroSourceIso).inv.app A ≫
      (HP 0).map (F.rightDerivedFunctorPlusUnith.app I) ≫
      (F.rightDerivedFunctorPlusSingleUnitZeroTargetIso).hom.app A) ≫
      (δ ((S 0).obj A) 0).hom = _
  rw [canonicalTotalSingleUnitZeroTargetIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← h, Iso.hom_inv_id_assoc]

section LeftExact

variable [PreservesFiniteLimits F]

/-- The shifted degree-zero comparison transported to the total singleton. -/
def canonicalTotalSingleHomologyIsoZero (n : ℤ) (A : C) :
    (HT n).obj (R.obj ((S n).obj A)) ≅ (HT 0).obj (R.obj ((S 0).obj A)) :=
  (δ ((S n).obj A) n).symm ≪≫ (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).app A ≪≫
    (δ ((S 0).obj A) 0)

/-- The shifted degree-zero, actual-unit-normalized singleton comparison with F. -/
def canonicalTotalSingleHomologyIsoSelf (n : ℤ) (A : C) :
    (HT n).obj (R.obj ((S n).obj A)) ≅ F.obj A :=
  (δ ((S n).obj A) n).symm ≪≫ (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).app A

/-- The transported singleton comparison retains the literal coefficient morphism. -/
@[reassoc]
theorem canonicalTotalSingleHomologyIsoSelf_naturality (n : ℤ) {A B : C} (f : A ⟶ B) :
    (HT n).map (R.map ((S n).map f)) ≫ (F.canonicalTotalSingleHomologyIsoSelf n B).hom =
      (F.canonicalTotalSingleHomologyIsoSelf n A).hom ≫ F.map f := by
  rw [F.canonicalTotalCohomologyMap_transport]
  simp only [canonicalTotalSingleHomologyIsoSelf, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  have h := (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.naturality f
  simpa only [rightDerivedFunctorPlusSingleHomology, Functor.comp_map, Category.assoc] using
    congrArg (fun a ↦ (δ ((S n).obj A) n).inv ≫ a) h

/-- Unit and singleton normalization transport as an equality of their composite maps. -/
@[reassoc]
theorem canonicalTotalSingleUnit_comp_self_transport (n : ℤ) (A : C) :
    F.canonicalTotalSingleUnit n A ≫ (F.canonicalTotalSingleHomologyIsoSelf n A).hom =
      (F.rightDerivedFunctorPlusSingleUnit n).app A ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app A := by
  simp only [canonicalTotalSingleUnit, canonicalTotalSingleHomologyIsoSelf,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

instance canonicalTotalSingleUnit_zero_isIso (A : C) : IsIso (F.canonicalTotalSingleUnit 0 A) := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  dsimp only [canonicalTotalSingleUnit]
  infer_instance

/-- The transported shift comparison followed by the inverse of the total zero unit. -/
theorem canonicalTotalSingleHomologyIsoSelf_eq_shift_zeroUnit (n : ℤ) (A : C) :
    F.canonicalTotalSingleHomologyIsoSelf n A =
      F.canonicalTotalSingleHomologyIsoZero n A ≪≫
        (asIso (F.canonicalTotalSingleUnit 0 A)).symm := by
  let e := F.canonicalTotalSingleOrdinaryIso 0 A ≪≫ F.rightDerivedZeroIsoSelf.app A
  have he : e = (asIso (F.canonicalTotalSingleUnit 0 A)).symm := by
    apply Iso.ext
    apply (cancel_epi (F.canonicalTotalSingleUnit 0 A)).1
    have h := congrArg (fun η ↦ η.app A) F.rightDerivedZeroIsoSelf_inv_hom_id
    calc
      F.canonicalTotalSingleUnit 0 A ≫ e.hom =
          F.toRightDerivedZero.app A ≫ F.rightDerivedZeroIsoSelf.hom.app A := by
        simp only [e, Iso.trans_hom,
          canonicalTotalSingleUnit_zero_comp_ordinaryIso_assoc]
      _ = 𝟙 (F.obj A) := by simpa only [NatTrans.comp_app] using h
      _ = F.canonicalTotalSingleUnit 0 A ≫ (asIso (F.canonicalTotalSingleUnit 0 A)).inv :=
        (asIso (F.canonicalTotalSingleUnit 0 A)).hom_inv_id.symm
  rw [← he]
  apply Iso.ext
  simp only [canonicalTotalSingleHomologyIsoSelf, canonicalTotalSingleHomologyIsoZero,
    canonicalTotalSingleOrdinaryIso, e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, rightDerivedFunctorPlusSingleHomologyIsoSelf,
    NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp]
  rw [F.rightDerivedFunctorPlusSingleIso_zero_eq_singleZeroIso]

end LeftExact

end CategoryTheory.Functor
