/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.UnboundedRightDerivedNatTrans

/-!
# Actual model computations and common-span independence

The generic native right-derived unit computes every K-injective complex.
Together with the quasi-isomorphism in an actual native model resolution,
this gives its concrete realization on the original complex. The original
cochain augmentation and coefficient maps have their literal values under
that realization.

Actual augmentation-compatible maps give the realization square. The
constructed common-span maps compare arbitrary model resolutions, while
the generated smart model supplies the original cochain-map square. No
resolution computation, map equality, or output isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.UnboundedRightDerivedModels

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

abbrev Resolution (I : CochainComplex C ℤ) :=
  (UnboundedInjectiveModels.localizer (C := C)).RightResolution I

local instance resolution_quasiIso (I : CochainComplex C ℤ) (r : Resolution I) : QuasiIso r.w := r.hw

/-- This realization uses the actual resolution augmentation and the
original native computation unit on its K-injective target. -/
def realization (I : CochainComplex C ℤ) (r : Resolution I) :
    (UnboundedRightDerived.functor F).obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj r.X₁.obj) :=
  (UnboundedRightDerived.functor F).mapIso (asIso (DerivedCategory.Q.map r.w)) ≪≫
    (UnboundedRightDerived.computationIso F r.X₁.obj).symm

/-- The augmentation readout is the original coefficient cochain map. -/
@[reassoc]
theorem unit_realization (I : CochainComplex C ℤ) (r : Resolution I) :
    UnboundedRightDerived.unit F I ≫ (realization F I r).hom =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map r.w) := by
  dsimp only [realization, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← (UnboundedRightDerived.unitNat F).naturality r.w, Category.assoc]
  simp only [UnboundedRightDerived.computationIso, asIso_hom, asIso_inv,
    IsIso.hom_inv_id, Category.comp_id]

@[reassoc]
theorem computation_naturality {I J : CochainComplex C ℤ} [I.IsKInjective] [J.IsKInjective]
    (f : I ⟶ J) :
    (UnboundedRightDerived.functor F).map (DerivedCategory.Q.map f) ≫
        (UnboundedRightDerived.computationIso F J).inv =
      (UnboundedRightDerived.computationIso F I).inv ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  apply (cancel_mono (UnboundedRightDerived.computationIso F J).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    (UnboundedRightDerived.unitNat F).naturality f]
  simp only [← Category.assoc, UnboundedRightDerived.computationIso,
    asIso_inv, IsIso.inv_hom_id, Category.id_comp]

/-- An actual literal augmentation square induces the native derived
realization square. The only equality input concerns the original maps. -/
@[reassoc]
theorem realization_square {I J : CochainComplex C ℤ} (r : Resolution I) (s : Resolution J)
    (f : I ⟶ J) (u : r.X₁.obj ⟶ s.X₁.obj) (h : r.w ≫ u = f ≫ s.w) :
    (UnboundedRightDerived.functor F).map (DerivedCategory.Q.map f) ≫ (realization F J s).hom =
      (realization F I r).hom ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map u) := by
  dsimp only [realization, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← h,
    Functor.map_comp, Functor.map_comp, Category.assoc, computation_naturality]
  simp only [Category.assoc]

@[reassoc]
theorem resolution_morphism {I : CochainComplex C ℤ} {r s : Resolution I} (u : r ⟶ s) :
    (realization F I s).hom = (realization F I r).hom ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map u.f.hom) := by
  simpa only [Functor.map_id, Category.id_comp] using
    realization_square F r s (𝟙 I) u.f.hom (by simpa only [Category.id_comp] using u.comm)

/-- The previously constructed actual common-span map compares every
model resolution with the generated one. -/
@[reassoc]
theorem generated_domination (I : CochainComplex C ℤ) (r : Resolution I) :
    (realization F I r).hom =
      (realization F I (UnboundedInjectiveModels.rightResolution I)).hom ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (UnboundedInjectiveModels.domination I r).f.hom) :=
  resolution_morphism F (UnboundedInjectiveModels.domination I r)

def generated (I : CochainComplex C ℤ) :=
  realization F I (UnboundedInjectiveModels.rightResolution I)

@[reassoc]
theorem generated_map {I J : CochainComplex C ℤ} (f : I ⟶ J) :
    (UnboundedRightDerived.functor F).map (DerivedCategory.Q.map f) ≫ (generated F J).hom =
      (generated F I).hom ≫ DerivedCategory.Q.map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (SmartInjectiveModelMaps.map f)) :=
  realization_square F (UnboundedInjectiveModels.rightResolution I)
    (UnboundedInjectiveModels.rightResolution J) f (SmartInjectiveModelMaps.map f)
    (SmartInjectiveModelMaps.map_comm f)

/-- Two actual literal lifts of the same augmentation square induce the
same coefficient map under native Q. This follows from the earned
realization and does not require an input equality of derived maps. -/
theorem compatible_lifts_agree {I J : CochainComplex C ℤ} (r : Resolution I) (s : Resolution J)
    (f : I ⟶ J) (u v : r.X₁.obj ⟶ s.X₁.obj)
    (hu : r.w ≫ u = f ≫ s.w) (hv : r.w ≫ v = f ≫ s.w) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map u) =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map v) := by
  apply (cancel_epi (realization F I r).hom).1
  rw [← realization_square F r s f u hu, ← realization_square F r s f v hv]

/-- Any actual corrected lift has the same coefficient value as the
original generated map, even when the coefficient functor is merely additive. -/
theorem generated_lift_agrees {I J : CochainComplex C ℤ} (f : I ⟶ J)
    (u : UnboundedInjectiveModels.model I ⟶ UnboundedInjectiveModels.model J)
    (h : UnboundedInjectiveModels.unit I ≫ u = f ≫ UnboundedInjectiveModels.unit J) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map u) =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (SmartInjectiveModelMaps.map f)) :=
  compatible_lifts_agree F (UnboundedInjectiveModels.rightResolution I)
    (UnboundedInjectiveModels.rightResolution J) f u (SmartInjectiveModelMaps.map f) h
    (SmartInjectiveModelMaps.map_comm f)

variable {F} {G : C ⥤ D} [G.Additive]

@[reassoc]
theorem coefficient_computation (τ : F ⟶ G) (J : CochainComplex C ℤ) [J.IsKInjective] :
    (UnboundedRightDerivedNatTrans.map τ).app (DerivedCategory.Q.obj J) ≫
        (UnboundedRightDerived.computationIso G J).inv =
      (UnboundedRightDerived.computationIso F J).inv ≫
        DerivedCategory.Q.map ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app J) := by
  apply (cancel_mono (UnboundedRightDerived.computationIso G J).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    ← UnboundedRightDerivedNatTrans.unit_factor]
  simp only [← Category.assoc, UnboundedRightDerived.computationIso,
    asIso_inv, IsIso.inv_hom_id, Category.id_comp]

/-- Coefficient naturality retains the actual coefficient map on each
chosen model, and hence on the generated model and all common spans. -/
@[reassoc]
theorem coefficient_realization (τ : F ⟶ G) (I : CochainComplex C ℤ) (r : Resolution I) :
    (UnboundedRightDerivedNatTrans.map τ).app (DerivedCategory.Q.obj I) ≫
        (realization G I r).hom =
      (realization F I r).hom ≫
        DerivedCategory.Q.map ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app r.X₁.obj) := by
  dsimp only [realization, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← (UnboundedRightDerivedNatTrans.map τ).naturality (DerivedCategory.Q.map r.w),
    Category.assoc, coefficient_computation]
  simp only [Category.assoc]

end CochainComplex.UnboundedRightDerivedModels
