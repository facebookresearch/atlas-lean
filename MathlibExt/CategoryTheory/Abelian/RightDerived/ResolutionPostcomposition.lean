/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison

/-!
# Resolution formula for the canonical postcomposition comparison

The public comparison is assembled on homotopy categories. Its components agree with the
actual injective-resolution and mapped-homology comparisons, in every natural degree.
Naturality in an ordinary functor transformation then gives a formula on resolution classes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive] [U.PreservesHomology]

private theorem mapHomotopyCategoryCompIso_refl_inv_quotient (K : CochainComplex C ℕ) :
    (F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ U)) (.up ℕ)).inv.app
        ((HomotopyCategory.quotient C (.up ℕ)).obj K) = 𝟙 _ := rfl

private theorem mapHomotopyCategoryHomologyIso_hom_quotient (K : CochainComplex D ℕ)
    (n : ℕ) :
    (mapHomotopyCategoryHomologyIso U (.up ℕ) n).hom.app
        ((HomotopyCategory.quotient D (.up ℕ)).obj K) =
      (HomotopyCategory.homologyFunctorFactors E (.up ℕ) n).hom.app
          ((U.mapHomologicalComplex (.up ℕ)).obj K) ≫
        (mapHomologicalComplexHomologyIso U (.up ℕ) n).hom.app K ≫
          U.map ((HomotopyCategory.homologyFunctorFactors D (.up ℕ) n).inv.app K) := by
  unfold mapHomotopyCategoryHomologyIso
  dsimp only [CategoryTheory.Quotient.natIsoLift, CategoryTheory.Quotient.natTransLift,
    Functor.isoWhiskerLeft, Functor.isoWhiskerRight, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, NatTrans.comp_app]
  rw [Functor.mapHomotopyCategoryFactors_hom_app, Functor.map_id, Category.id_comp]
  rfl

/-- The canonical postcomposition isomorphism has the actual resolution component formula. -/
theorem rightDerivedCompIso_hom_app_resolution {X : C} (R : InjectiveResolution X) (n : ℕ) :
    (F.rightDerivedCompIso U n).hom.app X =
      (R.isoRightDerivedObj (F ⋙ U) n).hom ≫
        (mapHomologicalComplexHomologyIso U (.up ℕ) n).hom.app
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex) ≫
            U.map ((R.isoRightDerivedObj F n).inv) := by
  let H := HomotopyCategory.homologyFunctor E (.up ℕ) n
  let J := HomotopyCategory.homologyFunctor D (.up ℕ) n
  let A := U.mapHomotopyCategory (.up ℕ)
  let K := (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let kF := R.isoRightDerivedToHomotopyCategoryObj F
  let kFU := R.isoRightDerivedToHomotopyCategoryObj (F ⋙ U)
  let c := F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ U)) (.up ℕ)
  let b := mapHomotopyCategoryHomologyIso U (.up ℕ) n
  let Y := (F.rightDerivedToHomotopyCategory).obj X
  have hk : kFU.hom = c.inv.app ((injectiveResolutions C).obj X) ≫ A.map kF.hom := by
    have h := c.inv.naturality R.iso.hom
    change ((F ⋙ U).mapHomotopyCategory (.up ℕ)).map R.iso.hom =
      c.inv.app ((injectiveResolutions C).obj X) ≫
        A.map ((F.mapHomotopyCategory (.up ℕ)).map R.iso.hom)
    simpa only [Functor.comp_map, mapHomotopyCategoryCompIso_refl_inv_quotient,
      Category.comp_id] using h
  have hb : b.hom.app Y = H.map (A.map kF.hom) ≫
      b.hom.app ((HomotopyCategory.quotient D (.up ℕ)).obj K) ≫ U.map (J.map kF.inv) := by
    have h := b.hom.naturality kF.hom
    calc
      _ = (b.hom.app Y ≫ U.map (J.map kF.hom)) ≫ U.map (J.map kF.inv) := by
        rw [Category.assoc, ← U.map_comp, ← J.map_comp, kF.hom_inv_id,
          J.map_id, U.map_id, Category.comp_id]
      _ = (H.map (A.map kF.hom) ≫
          b.hom.app ((HomotopyCategory.quotient D (.up ℕ)).obj K)) ≫
            U.map (J.map kF.inv) :=
        congrArg (fun f => f ≫ U.map (J.map kF.inv)) h.symm
      _ = _ := Category.assoc _ _ _
  change H.map (c.inv.app ((injectiveResolutions C).obj X)) ≫ b.hom.app Y = _
  rw [hb, ← Category.assoc, ← H.map_comp, ← hk]
  rw [mapHomotopyCategoryHomologyIso_hom_quotient]
  simp only [InjectiveResolution.isoRightDerivedObj, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, U.map_comp, Category.assoc]

/-- The inverse comparison transports a mapped resolution class to the actual composite
resolution calculation. -/
theorem rightDerivedCompIso_inv_app_resolution {X : C} (R : InjectiveResolution X) (n : ℕ) :
    U.map ((R.isoRightDerivedObj F n).inv) ≫ (F.rightDerivedCompIso U n).inv.app X =
      (mapHomologicalComplexHomologyIso U (.up ℕ) n).inv.app
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex) ≫
        (R.isoRightDerivedObj (F ⋙ U) n).inv := by
  apply (cancel_mono (F.rightDerivedCompIso U n).hom.app X).1
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    rightDerivedCompIso_hom_app_resolution F U R n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app_assoc]

/-- Transport through the canonical postcomposition comparison is the actual homology map
of a natural transformation on the chosen resolution. -/
theorem rightDerivedCompIso_hom_naturality_functor
    (P : C ⥤ E) [P.Additive] (α : P ⟶ F ⋙ U) (X : C) (n : ℕ) :
    let R := injectiveResolution X
    (R.isoRightDerivedObj P n).inv ≫ (NatTrans.rightDerived α n).app X ≫
        (F.rightDerivedCompIso U n).hom.app X =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (.up ℕ)).app R.cocomplex) n ≫
        (mapHomologicalComplexHomologyIso U (.up ℕ) n).hom.app
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex) ≫
            U.map ((R.isoRightDerivedObj F n).inv) := by
  intro R
  have hNat : (R.isoRightDerivedObj P n).inv ≫ (NatTrans.rightDerived α n).app X =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (.up ℕ)).app R.cocomplex) n ≫
          (R.isoRightDerivedObj (F ⋙ U) n).inv := by
    rw [R.rightDerived_app_eq α n]
    simp only [HomologicalComplex.homologyFunctor_map, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hNat, Category.assoc,
    rightDerivedCompIso_hom_app_resolution F U R n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Functor
