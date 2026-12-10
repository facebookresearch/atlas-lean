/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison

/-!
# The zeroth derived unit under exact postcomposition

The canonical mapped homology comparison preserves the cycle projection. Apply this to the
actual injective-resolution coaugmentation to obtain the degree-zero unit compatibility for
the public right-derived composition isomorphism. No bound on the source or on the right
derived functors is imposed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (U : D ⥤ E) [U.Additive] [U.PreservesHomology]

/-- The actual mapped homology isomorphism preserves the native cycle projection. -/
theorem mapHomologyIso_homologyπ (S : ShortComplex D) [S.HasHomology] :
    (S.map U).homologyπ ≫ (S.mapHomologyIso U).hom =
      (S.mapCyclesIso U).hom ≫ U.map S.homologyπ := by
  let h := S.leftHomologyData
  rw [h.mapHomologyIso_eq U, h.mapCyclesIso_eq U]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  calc
    _ = (h.map U).cyclesIso.hom ≫ U.map h.π ≫ U.map h.homologyIso.inv := by
      rw [← Category.assoc, (h.map U).homologyπ_comp_homologyIso_hom]
    _ = (h.map U).cyclesIso.hom ≫ U.map (h.π ≫ h.homologyIso.inv) := by
      rw [U.map_comp, Category.assoc]
    _ = (h.map U).cyclesIso.hom ≫ U.map (h.cyclesIso.inv ≫ S.homologyπ) :=
      congrArg (fun f => (h.map U).cyclesIso.hom ≫ U.map f)
        h.π_comp_homologyIso_inv
    _ = _ := by rw [U.map_comp, Category.assoc]

end CategoryTheory.ShortComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- The mapped degree-zero cycles comparison carries the actual resolution coaugmentation. -/
theorem toRightDerivedZero'_mapCyclesIso {X : C} (R : InjectiveResolution X) :
    R.toRightDerivedZero' (F ⋙ U) ≫
        ((((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex).sc 0).mapCyclesIso U).hom =
      U.map (R.toRightDerivedZero' F) := by
  let K : CochainComplex D ℕ := (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let L : CochainComplex E ℕ := ((F ⋙ U).mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let S := K.sc 0
  apply (cancel_mono (U.map S.iCycles)).1
  simp only [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
  change R.toRightDerivedZero' (F ⋙ U) ≫ L.iCycles 0 =
    U.map (R.toRightDerivedZero' F) ≫ U.map (K.iCycles 0)
  rw [toRightDerivedZero'_comp_iCycles, ← U.map_comp, toRightDerivedZero'_comp_iCycles]
  rfl

/-- The mapped homology comparison preserves the actual degree-zero augmentation class. -/
theorem toRightDerivedZero'_mapHomology {X : C} (R : InjectiveResolution X) :
    R.toRightDerivedZero' (F ⋙ U) ≫
        (((F ⋙ U).mapHomologicalComplex (.up ℕ)).obj R.cocomplex).homologyπ 0 ≫
        (Functor.mapHomologicalComplexHomologyIso U (.up ℕ) 0).hom.app
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex) =
      U.map (R.toRightDerivedZero' F ≫
        ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex).homologyπ 0) := by
  let K : CochainComplex D ℕ := (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let S := K.sc 0
  change R.toRightDerivedZero' (F ⋙ U) ≫ (S.map U).homologyπ ≫
    (S.mapHomologyIso U).hom = U.map (R.toRightDerivedZero' F ≫ S.homologyπ)
  rw [Category.assoc, ShortComplex.mapHomologyIso_homologyπ, ← Category.assoc,
    toRightDerivedZero'_mapCyclesIso, ← U.map_comp]

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- The public canonical composition isomorphism commutes with the native zero unit. -/
theorem rightDerivedCompIso_zero_unit (X : C) :
    (F ⋙ U).toRightDerivedZero.app X ≫ (F.rightDerivedCompIso U 0).hom.app X =
      U.map (F.toRightDerivedZero.app X) := by
  let R := injectiveResolution X
  let K : CochainComplex D ℕ := (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let L : CochainComplex E ℕ := ((F ⋙ U).mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  -- The explicit expansion preserves the native chosen functors; it only exposes their
  -- quotient-factor isomorphisms on the actual resolution object.
  unfold rightDerivedCompIso mapHomotopyCategoryHomologyIso
    mapHomotopyCategoryCompIso mapHomotopyCategoryFactors
    HomotopyCategory.homologyFunctorFactors HomotopyCategory.homologyFunctor
    Functor.toRightDerivedZero
  dsimp only [Functor.isoWhiskerLeft, Functor.isoWhiskerRight, Functor.mapHomotopyCategory,
    Functor.mapHomologicalComplexCompIso, CategoryTheory.Quotient.natIsoLift,
    CategoryTheory.Quotient.natTransLift, CategoryTheory.Quotient.lift.isLift,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  simp only [Functor.map_id, Category.comp_id, Category.id_comp, Functor.map_comp]
  change R.toRightDerivedZero' (F ⋙ U) ≫ L.homologyπ 0 ≫
    (mapHomologicalComplexHomologyIso U (.up ℕ) 0).hom.app K =
      U.map (R.toRightDerivedZero' F ≫ K.homologyπ 0)
  exact InjectiveResolution.toRightDerivedZero'_mapHomology F U R

/-- The inverse public comparison carries the mapped native zero unit back to the composite. -/
theorem rightDerivedCompIso_zero_unit_inv (X : C) :
    U.map (F.toRightDerivedZero.app X) ≫ (F.rightDerivedCompIso U 0).inv.app X =
      (F ⋙ U).toRightDerivedZero.app X := by
  rw [← rightDerivedCompIso_zero_unit F U X, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

end CategoryTheory.Functor
