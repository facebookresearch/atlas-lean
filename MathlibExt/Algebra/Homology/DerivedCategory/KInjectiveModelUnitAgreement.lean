/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.HomotopyRightDerivedTriangulated
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# K-injective models and the right-derived unit

Assume the source is Grothendieck abelian, giving K-injective resolutions of
every cochain complex. A quasi-isomorphism into a K-injective model becomes an
isomorphism in the derived category, and the universal right-derived unit is
invertible at that model. Their composite gives model agreement and its unit
equation. Naturality follows from the commuting model-unit square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe wG uC vC uL vL uH vH

variable {C : Type uC} [Category.{vC} C] [Abelian C] [IsGrothendieckAbelian.{wG} C]
  {D : Type uL} [Category.{vL} D] {H : Type uH} [Category.{vH} H]
  (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)
  (L : HomotopyCategory C (ComplexShape.up ℤ) ⥤ D)
  [L.IsLocalization (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
  (RF : D ⥤ H) (η : F ⟶ L ⋙ RF)
  [RF.IsRightDerivedFunctor η (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

private theorem pointwiseFromActualFactory :
    F.HasPointwiseRightDerivedFunctor (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
  HomotopyCategory.KInjectiveResolution.hasPointwiseRightDerivedFunctor C F

private theorem unitIsIsoAtActualKInjective (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (η.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) := by
  let M : HomotopyCategory.KInjectiveResolution.Model C :=
    ⟨(HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I,
      CochainComplex.IsKInjective.rightOrthogonal I⟩
  exact (HomotopyCategory.KInjectiveResolution.derives C F).isIso_of_isRightDerivedFunctor η M

/-- Instantiate the total-right-derived functor using the
K-injective factory. This does not define a new derivation engine. -/
def nativeRightDerivedFromKInjectives : D ⥤ H := by
  letI : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
    exact pointwiseFromActualFactory F
  exact F.totalRightDerived L (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The canonical unit is the left-Kan-extension unit. -/
def nativeRightDerivedFromKInjectivesUnit : F ⟶ L ⋙ nativeRightDerivedFromKInjectives F L := by
  letI : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
    exact pointwiseFromActualFactory F
  exact F.totalRightDerivedUnit L (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

theorem nativeRightDerivedFromKInjectives_isRightDerivedFunctor :
    (nativeRightDerivedFromKInjectives F L).IsRightDerivedFunctor
      (nativeRightDerivedFromKInjectivesUnit F L)
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
  letI := pointwiseFromActualFactory F
  dsimp only [nativeRightDerivedFromKInjectives, nativeRightDerivedFromKInjectivesUnit]
  infer_instance

private def localizedModelIso {A I : CochainComplex C ℤ} (u : A ⟶ I) [QuasiIso u] :
    L.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj A) ≅
      L.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) :=
  Localization.isoOfHom L (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u)
    (by
      rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
      change QuasiIso u
      infer_instance)

/-- The model comparison is obtained from the localized augmentation
and the right-derived unit at its K-injective target. -/
def rightDerivedKInjectiveModelIso {A I : CochainComplex C ℤ}
    (u : A ⟶ I) [QuasiIso u] [I.IsKInjective] :
    F.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≅
      RF.obj (L.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj A)) := by
  letI : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
    exact pointwiseFromActualFactory F
  letI : IsIso (η.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) := by
    exact unitIsIsoAtActualKInjective F L RF η I
  exact asIso (η.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) ≪≫
    (RF.mapIso (Localization.isoOfHom L
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u) (by
        rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
        change QuasiIso u
        infer_instance))).symm

@[reassoc]
theorem rightDerivedKInjectiveModelIso_localized_unit
    {A I : CochainComplex C ℤ} (u : A ⟶ I) [QuasiIso u] [I.IsKInjective] :
    (rightDerivedKInjectiveModelIso F L RF η u).hom ≫
        RF.map (L.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u)) =
      η.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) := by
  let e := localizedModelIso L u
  simp only [rightDerivedKInjectiveModelIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, asIso_hom]
  rw [Category.assoc, ← RF.map_comp]
  change η.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≫
    RF.map (e.inv ≫ e.hom) = _
  rw [e.inv_hom_id, RF.map_id]
  simpa only using! Category.comp_id
    (η.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I))

/-- The supplied model augmentation retains the original universal unit. -/
@[reassoc]
theorem rightDerivedKInjectiveModelIso_unit
    {A I : CochainComplex C ℤ} (u : A ⟶ I) [QuasiIso u] [I.IsKInjective] :
    F.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u) ≫
        (rightDerivedKInjectiveModelIso F L RF η u).hom =
      η.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj A) := by
  let e := RF.mapIso (localizedModelIso L u)
  have he : e.hom = RF.map (L.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u)) := rfl
  apply (cancel_mono e.hom).1
  rw [he, Category.assoc, rightDerivedKInjectiveModelIso_localized_unit]
  exact η.naturality ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u)

/-- Agreement is natural for the maps between two supplied models
whose augmentations commute with the original source map. -/
@[reassoc]
theorem rightDerivedKInjectiveModelIso_naturality
    {A B I J : CochainComplex C ℤ} (f : A ⟶ B) (t : I ⟶ J)
    (uA : A ⟶ I) (uB : B ⟶ J) [QuasiIso uA] [QuasiIso uB]
    [I.IsKInjective] [J.IsKInjective] (h : uA ≫ t = f ≫ uB) :
    F.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map t) ≫
        (rightDerivedKInjectiveModelIso F L RF η uB).hom =
      (rightDerivedKInjectiveModelIso F L RF η uA).hom ≫
        RF.map (L.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let eB := RF.mapIso (localizedModelIso L uB)
  have hq : q.map uA ≫ q.map t = q.map f ≫ q.map uB := by
    rw [← q.map_comp, ← q.map_comp, h]
  have hL : L.map (q.map uA) ≫ L.map (q.map t) =
      L.map (q.map f) ≫ L.map (q.map uB) := by
    rw [← L.map_comp, ← L.map_comp, hq]
  have heB : eB.hom = RF.map (L.map (q.map uB)) := rfl
  apply (cancel_mono eB.hom).1
  rw [heB]
  calc
    (F.map (q.map t) ≫ (rightDerivedKInjectiveModelIso F L RF η uB).hom) ≫
        RF.map (L.map (q.map uB)) = F.map (q.map t) ≫ η.app (q.obj J) := by
      rw [Category.assoc, rightDerivedKInjectiveModelIso_localized_unit]
    _ = η.app (q.obj I) ≫ RF.map (L.map (q.map t)) := η.naturality (q.map t)
    _ = ((rightDerivedKInjectiveModelIso F L RF η uA).hom ≫
        RF.map (L.map (q.map uA))) ≫ RF.map (L.map (q.map t)) := by
      rw [rightDerivedKInjectiveModelIso_localized_unit]
    _ = (rightDerivedKInjectiveModelIso F L RF η uA).hom ≫
        (RF.map (L.map (q.map uA)) ≫ RF.map (L.map (q.map t))) := Category.assoc _ _ _
    _ = (rightDerivedKInjectiveModelIso F L RF η uA).hom ≫
        RF.map (L.map (q.map uA) ≫ L.map (q.map t)) := by rw [RF.map_comp]
    _ = (rightDerivedKInjectiveModelIso F L RF η uA).hom ≫
        RF.map (L.map (q.map f) ≫ L.map (q.map uB)) := by rw [hL]
    _ = ((rightDerivedKInjectiveModelIso F L RF η uA).hom ≫
        RF.map (L.map (q.map f))) ≫ RF.map (L.map (q.map uB)) := by
      rw [RF.map_comp, Category.assoc]

/-- Canonical model agreement instantiates the total-right
derived functor and its unit using the factory. -/
def nativeRightDerivedKInjectiveModelIso {A I : CochainComplex C ℤ}
    (u : A ⟶ I) [QuasiIso u] [I.IsKInjective] :
    F.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≅
      (nativeRightDerivedFromKInjectives F L).obj
        (L.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj A)) := by
  letI := nativeRightDerivedFromKInjectives_isRightDerivedFunctor F L
  exact rightDerivedKInjectiveModelIso F L
    (nativeRightDerivedFromKInjectives F L) (nativeRightDerivedFromKInjectivesUnit F L) u

end CategoryTheory.Functor
