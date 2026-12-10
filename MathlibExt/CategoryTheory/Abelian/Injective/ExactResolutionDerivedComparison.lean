/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ExactResolutionFunctor
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Natural derived comparisons for actual exact resolution functors

An actual exact injective-resolution functor computes every ordinary
right-derived functor naturally. Native coefficient maps commute with
this comparison. Any augmentation-compatible map between two actual
resolutions induces the same canonical change-of-resolution map, and
that induced map is an isomorphism without an invertibility assumption
on the original cochain map. Structural I/S data supplies the required
resolution existence and retains the original quotient-then-unit maps.
-/

@[expose] public noncomputable section

universe uC vC uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ExactInjectiveResolutionFunctor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (R : ExactInjectiveResolutionFunctor C)

/-- The actual selected resolutions earn the native existence hypothesis. -/
theorem hasInjectiveResolutions : HasInjectiveResolutions C :=
  ⟨fun X => ⟨⟨R.resolution X⟩⟩⟩

section Derived

variable [HasInjectiveResolutions C]

/-- Homology of the coefficient image of the original selected complexes. -/
def computedRightDerived (F : C ⥤ D) [F.Additive] (n : ℕ) : C ⥤ D :=
  R.J ⋙ (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n)

/-- The native object comparisons assemble using the original unit square. -/
def rightDerivedNatIso (F : C ⥤ D) [F.Additive] (n : ℕ) :
    F.rightDerived n ≅ R.computedRightDerived F n :=
  NatIso.ofComponents (fun X => (R.resolution X).isoRightDerivedObj F n) (by
    intro X Y f
    exact InjectiveResolution.isoRightDerivedObj_hom_naturality f
      (R.resolution X) (R.resolution Y) (R.J.map f)
      (by
        simpa only [CochainComplex.single₀_map_f_zero] using
          (R.resolutionHom f).ι_f_zero_comp_hom_f_zero) F n)

@[simp]
theorem rightDerivedNatIso_app (F : C ⥤ D) [F.Additive] (n : ℕ) (X : C) :
    (R.rightDerivedNatIso F n).app X = (R.resolution X).isoRightDerivedObj F n := rfl

/-- An arbitrary coefficient transformation acts on the same actual complexes. -/
def computedCoefficientMap {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) (n : ℕ) : R.computedRightDerived F n ⟶ R.computedRightDerived G n :=
  whiskerLeft R.J (whiskerRight
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ))
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n))

@[simp]
theorem computedCoefficientMap_app {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) (n : ℕ) (X : C) :
    (R.computedCoefficientMap α n).app X =
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app (R.J.obj X)) := rfl

/-- The ordinary derived coefficient map is the original native cochain map. -/
@[reassoc]
theorem rightDerivedNatIso_coefficient {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived α n ≫ (R.rightDerivedNatIso G n).hom =
      (R.rightDerivedNatIso F n).hom ≫ R.computedCoefficientMap α n := by
  ext X
  change (NatTrans.rightDerived α n).app X ≫
      ((R.resolution X).isoRightDerivedObj G n).hom =
    ((R.resolution X).isoRightDerivedObj F n).hom ≫
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app (R.J.obj X))
  rw [InjectiveResolution.rightDerived_app_eq α (R.resolution X) n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The ordinary degree-zero unit is the original augmentation followed by
the native cycles-to-homology comparison in this selected resolution. -/
@[reassoc]
theorem toRightDerivedZero_comp_rightDerivedNatIso (F : C ⥤ D) [F.Additive] (X : C) :
    F.toRightDerivedZero.app X ≫ (R.rightDerivedNatIso F 0).hom.app X =
      (R.resolution X).toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (R.J.obj X))).hom := by
  change F.toRightDerivedZero.app X ≫
      ((R.resolution X).isoRightDerivedObj F 0).hom = _
  rw [InjectiveResolution.toRightDerivedZero_eq (R.resolution X) F]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Before passing to homology, that unit retains the actual termwise
coefficient image of the original degree-zero structural inclusion. -/
@[reassoc]
theorem selectedUnit_comp_iCycles (F : C ⥤ D) [F.Additive] (X : C) :
    (R.resolution X).toRightDerivedZero' F ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (R.J.obj X)).iCycles 0 =
      F.map ((R.unit.app X).f 0) :=
  (R.resolution X).toRightDerivedZero'_comp_iCycles F

/-- A canonical change of actual resolution functor, through the same native derived functor. -/
def computedChangeIso (R' : ExactInjectiveResolutionFunctor C)
    (F : C ⥤ D) [F.Additive] (n : ℕ) :
    R.computedRightDerived F n ≅ R'.computedRightDerived F n :=
  (R.rightDerivedNatIso F n).symm ≪≫ R'.rightDerivedNatIso F n

@[simp]
theorem computedChangeIso_self_hom (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (R.computedChangeIso R F n).hom = 𝟙 (R.computedRightDerived F n) := by
  ext X
  change ((R.resolution X).isoRightDerivedObj F n).inv ≫
    ((R.resolution X).isoRightDerivedObj F n).hom = 𝟙 _
  exact ((R.resolution X).isoRightDerivedObj F n).inv_hom_id

/-- Successive changes compose on the original computed homology objects. -/
@[reassoc]
theorem computedChangeIso_comp (R' R'' : ExactInjectiveResolutionFunctor C)
    (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (R.computedChangeIso R' F n).hom ≫ (R'.computedChangeIso R'' F n).hom =
      (R.computedChangeIso R'' F n).hom := by
  ext X
  change (((R.resolution X).isoRightDerivedObj F n).inv ≫
      ((R'.resolution X).isoRightDerivedObj F n).hom) ≫
      (((R'.resolution X).isoRightDerivedObj F n).inv ≫
        ((R''.resolution X).isoRightDerivedObj F n).hom) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- An actual cochain map compatible with the two original augmentations induces
the canonical change map; no desired homology equality or invertibility is a premise. -/
theorem computed_map_eq_changeIso (R' : ExactInjectiveResolutionFunctor C)
    (F : C ⥤ D) [F.Additive] (n : ℕ) (X : C)
    (φ : R.J.obj X ⟶ R'.J.obj X)
    (hφ : (R.unit.app X).f 0 ≫ φ.f 0 = (R'.unit.app X).f 0) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φ =
      ((R.computedChangeIso R' F n).app X).hom := by
  let K := F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n
  let e := (R.resolution X).isoRightDerivedObj F n
  let e' := (R'.resolution X).isoRightDerivedObj F n
  have h : e.hom ≫ K.map φ = e'.hom := by
    have h := InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 X)
      (R.resolution X) (R'.resolution X) φ
      (by simpa only [Category.id_comp] using hφ) F n
    simpa only [Functor.map_id, Category.id_comp] using h.symm
  calc
    K.map φ = e.inv ≫ (e.hom ≫ K.map φ) := by
      rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
    _ = e.inv ≫ e'.hom := by rw [h]
    _ = ((R.computedChangeIso R' F n).app X).hom := rfl

/-- The coefficient homology map is an isomorphism even when the original
augmentation-compatible cochain map has no invertibility assumption. -/
theorem isIso_computed_map (R' : ExactInjectiveResolutionFunctor C)
    (F : C ⥤ D) [F.Additive] (n : ℕ) (X : C)
    (φ : R.J.obj X ⟶ R'.J.obj X)
    (hφ : (R.unit.app X).f 0 ≫ φ.f 0 = (R'.unit.app X).f 0) :
    IsIso ((F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φ) := by
  rw [R.computed_map_eq_changeIso R' F n X φ hφ]
  infer_instance

/-- All actual augmentation-compatible comparison maps have the same derived effect. -/
theorem computed_map_independent (R' : ExactInjectiveResolutionFunctor C)
    (F : C ⥤ D) [F.Additive] (n : ℕ) (X : C)
    (φ ψ : R.J.obj X ⟶ R'.J.obj X)
    (hφ : (R.unit.app X).f 0 ≫ φ.f 0 = (R'.unit.app X).f 0)
    (hψ : (R.unit.app X).f 0 ≫ ψ.f 0 = (R'.unit.app X).f 0) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φ =
      (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map ψ := by
  rw [R.computed_map_eq_changeIso R' F n X φ hφ,
    R.computed_map_eq_changeIso R' F n X ψ hψ]

/-- Change of the actual resolution commutes with every original coefficient
transformation; no invertibility of the coefficient transformation is needed. -/
@[reassoc]
theorem computedChangeIso_coefficient (R' : ExactInjectiveResolutionFunctor C)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (n : ℕ) :
    R.computedCoefficientMap α n ≫ (R.computedChangeIso R' G n).hom =
      (R.computedChangeIso R' F n).hom ≫ R'.computedCoefficientMap α n := by
  ext X
  let eF := (R.resolution X).isoRightDerivedObj F n
  let eG := (R.resolution X).isoRightDerivedObj G n
  let eF' := (R'.resolution X).isoRightDerivedObj F n
  let eG' := (R'.resolution X).isoRightDerivedObj G n
  let a := (NatTrans.rightDerived α n).app X
  let c := (R.computedCoefficientMap α n).app X
  let c' := (R'.computedCoefficientMap α n).app X
  have hc : eF.hom ≫ c = a ≫ eG.hom := by
    have h := congrArg (fun τ => τ.app X) (R.rightDerivedNatIso_coefficient α n)
    exact h.symm
  have hc' : eF'.hom ≫ c' = a ≫ eG'.hom := by
    have h := congrArg (fun τ => τ.app X) (R'.rightDerivedNatIso_coefficient α n)
    exact h.symm
  change c ≫ (eG.inv ≫ eG'.hom) = (eF.inv ≫ eF'.hom) ≫ c'
  apply (cancel_epi eF.hom).mp
  calc
    eF.hom ≫ (c ≫ (eG.inv ≫ eG'.hom)) =
        (eF.hom ≫ c) ≫ (eG.inv ≫ eG'.hom) := by rw [Category.assoc]
    _ = (a ≫ eG.hom) ≫ (eG.inv ≫ eG'.hom) := by rw [hc]
    _ = a ≫ eG'.hom := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = eF'.hom ≫ c' := hc'.symm
    _ = eF.hom ≫ ((eF.inv ≫ eF'.hom) ≫ c') := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Derived

end CategoryTheory.ExactInjectiveResolutionFunctor

namespace CategoryTheory.ExactInjectiveSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (S : ExactInjectiveSequence C)

/-- The original monic unit into I(X) gives an actual native injective presentation. -/
theorem enoughInjectives : EnoughInjectives C := by
  constructor
  intro X
  exact ⟨{ J := S.I.obj X, injective := S.injective X, f := S.η.app X,
    mono := S.η_mono X }⟩

/-- Native resolution existence is earned directly by the actual I/S construction. -/
theorem hasInjectiveResolutions : HasInjectiveResolutions C :=
  S.toResolutionFunctor.hasInjectiveResolutions

/-- Mapping the actual resolution retains quotient followed by the next unit,
in the original I/S order and with no additional sign or degree reversal. -/
@[reassoc]
theorem mappedResolution_d (F : C ⥤ D) [F.Additive] (X : C) (p : ℕ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (S.resolutionComplex X)).d p (p + 1) =
      F.map (S.π.app (S.iterateObj X p)) ≫
        F.map (S.η.app (S.iterateObj X (p + 1))) := by
  change F.map ((S.resolutionComplex X).d p (p + 1)) = _
  rw [S.resolutionComplex_d, Functor.map_comp]

/-- Ordinary derived values are naturally computed by the original structural resolution. -/
def rightDerivedNatIso [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive] (n : ℕ) :
    F.rightDerived n ≅ S.resolutionFunctor ⋙
      (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n) :=
  S.toResolutionFunctor.rightDerivedNatIso F n

end CategoryTheory.ExactInjectiveSequence
