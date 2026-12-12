/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveResolutionMinusSingleReaderNaturality

/-!
# The canonical bounded-above singleton comparison

Singleton cohomology of bounded-above left derivation agrees naturally with
ordinary left derivation. The comparison can be computed using every actual
projective resolution, and its degree-zero counit agrees with the mapped
cochain singleton counit.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.Minus

variable (C : Type uC) [Category.{vC} C] [Abelian C]

/-- Single cochain complexes regarded as bounded-above complexes. -/
def singleFunctor (n : ℤ) : C ⥤ CochainComplex.Minus C :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor C n) (fun _ => ⟨n, inferInstance⟩)

/-- Degree zero recovers the singleton used by the projective augmentation. -/
@[simp]
theorem singleFunctor_obj_zero (X : C) :
    (singleFunctor C 0).obj X = ProjectiveResolution.singleMinusInput X := rfl

/-- The degree-zero singleton map is the map used by the projective augmentation. -/
@[simp]
theorem singleFunctor_map_zero {X Y : C} (f : X ⟶ Y) :
    (singleFunctor C 0).map f = ProjectiveResolution.singleMinusInputMap f := rfl

end CochainComplex.Minus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughProjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- Cohomology in degree `-p` of bounded-above left derivation of the degree-zero singleton. -/
def leftDerivedFunctorMinusSingleHomology (p : ℕ) : C ⥤ D :=
  (CochainComplex.Minus.singleFunctor C 0 ⋙ DerivedCategory.Minus.Q C) ⋙
    (F.leftDerivedFunctorMinus ⋙ (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D (-(p : ℤ))))

private def resolutionLift {X Y : C} (f : X ⟶ Y)
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) : ProjectiveResolution.Hom P Q f :=
  { hom := ProjectiveResolution.lift f P Q
    hom_f_zero_comp_π_f_zero := by simp }

/-- The canonical comparison with the ordinary left-derived functor. -/
def leftDerivedFunctorMinusSingleIso (p : ℕ) :
    F.leftDerivedFunctorMinusSingleHomology p ≅ F.leftDerived p :=
  NatIso.ofComponents
    (fun X => (projectiveResolution X).minusSingleReaderIso F p)
    (fun {X Y} f => by
      change (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D (-(p : ℤ))).map
        (F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map
          (ProjectiveResolution.singleMinusInputMap f))) ≫
            ((projectiveResolution Y).minusSingleReaderIso F p).hom = _
      exact (projectiveResolution X).minusSingleReaderIso_naturality F (projectiveResolution Y)
        (resolutionLift f (projectiveResolution X) (projectiveResolution Y)) p)

/-- Every projective resolution computes the same canonical singleton comparison. -/
theorem leftDerivedFunctorMinusSingleIso_app_eq {X : C} (P : ProjectiveResolution X) (p : ℕ) :
    (F.leftDerivedFunctorMinusSingleIso p).app X = P.minusSingleReaderIso F p := by
  apply Iso.ext
  have h := (projectiveResolution X).minusSingleReaderIso_naturality F P
    (resolutionLift (𝟙 X) (projectiveResolution X) P) p
  have hid : ProjectiveResolution.singleMinusInputMap (𝟙 X) =
      𝟙 (ProjectiveResolution.singleMinusInput X) := by
    ext : 1
    exact (CochainComplex.singleFunctor C 0).map_id X
  rw [hid] at h
  simp only [Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- The bounded-above singleton counit expressed through ordinary degree-zero left derivation. -/
def leftDerivedFunctorMinusSingleCounit : F.leftDerivedFunctorMinusSingleHomology 0 ⟶ F :=
  (F.leftDerivedFunctorMinusSingleIso 0).hom ≫ F.fromLeftDerivedZero

/-- A resolution computes the counit by its augmentation and extension homology. -/
theorem leftDerivedFunctorMinusSingleCounit_resolution {X : C} (P : ProjectiveResolution X) :
    F.leftDerivedFunctorMinusSingleCounit.app X =
      (P.minusSingleModelCohomologyIso F 0).hom ≫ P.actualSingleCounitReadout F := by
  change ((F.leftDerivedFunctorMinusSingleIso 0).app X).hom ≫ F.fromLeftDerivedZero.app X = _
  rw [F.leftDerivedFunctorMinusSingleIso_app_eq P 0]
  exact P.minusSingleReaderIso_nativeCounit F

/-- The canonical counit is the actual localized cochain singleton counit. -/
theorem leftDerivedFunctorMinusSingleCounit_cochain (X : C) :
    F.leftDerivedFunctorMinusSingleCounit.app X =
      ProjectiveResolution.minusSingleCohomologyCounit (X := X) F 0 ≫
        (ProjectiveResolution.mappedSingleHomologyZeroIso (X := X) F).hom := by
  change ((projectiveResolution X).minusSingleReaderIso F 0).hom ≫ F.fromLeftDerivedZero.app X = _
  exact (projectiveResolution X).minusSingleReaderIso_nativeCounit_eq_cochainCounit F

/-- Right exactness identifies singleton degree-zero cohomology with the coefficient functor. -/
def leftDerivedFunctorMinusSingleZeroIsoSelf [PreservesFiniteColimits F] :
    F.leftDerivedFunctorMinusSingleHomology 0 ≅ F :=
  F.leftDerivedFunctorMinusSingleIso 0 ≪≫ F.leftDerivedZeroIsoSelf

/-- The singleton self isomorphism has the singleton counit as its forward map. -/
theorem leftDerivedFunctorMinusSingleZeroIsoSelf_hom [PreservesFiniteColimits F] :
    F.leftDerivedFunctorMinusSingleZeroIsoSelf.hom = F.leftDerivedFunctorMinusSingleCounit := rfl

/-- The singleton counit followed by the self comparison's inverse is the identity. -/
@[reassoc (attr := simp)]
theorem leftDerivedFunctorMinusSingleCounit_comp_zeroIsoSelf_inv [PreservesFiniteColimits F] :
    F.leftDerivedFunctorMinusSingleCounit ≫ F.leftDerivedFunctorMinusSingleZeroIsoSelf.inv = 𝟙 _ :=
  F.leftDerivedFunctorMinusSingleZeroIsoSelf.hom_inv_id

/-- The inverse self comparison followed by the singleton counit is the identity. -/
@[reassoc (attr := simp)]
theorem leftDerivedFunctorMinusSingleZeroIsoSelf_inv_comp_counit [PreservesFiniteColimits F] :
    F.leftDerivedFunctorMinusSingleZeroIsoSelf.inv ≫ F.leftDerivedFunctorMinusSingleCounit = 𝟙 _ :=
  F.leftDerivedFunctorMinusSingleZeroIsoSelf.inv_hom_id

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughProjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The coefficient map on singleton cohomology is induced by the full bounded-above derived map. -/
def leftDerivedFunctorMinusSingleHomology (p : ℕ) :
    F.leftDerivedFunctorMinusSingleHomology p ⟶ G.leftDerivedFunctorMinusSingleHomology p :=
  whiskerLeft (CochainComplex.Minus.singleFunctor C 0 ⋙ DerivedCategory.Minus.Q C)
    (whiskerRight α.leftDerivedFunctorMinus
      (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D (-(p : ℤ))))

/-- The canonical singleton comparison is natural in coefficient transformations. -/
@[reassoc]
theorem leftDerivedFunctorMinusSingleIso_naturality (p : ℕ) :
    α.leftDerivedFunctorMinusSingleHomology p ≫ (G.leftDerivedFunctorMinusSingleIso p).hom =
      (F.leftDerivedFunctorMinusSingleIso p).hom ≫ NatTrans.leftDerived α p := by
  apply NatTrans.ext
  funext X
  change (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D (-(p : ℤ))).map
    (α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj
      (ProjectiveResolution.singleMinusInput X))) ≫
        ((projectiveResolution X).minusSingleReaderIso G p).hom = _
  exact (projectiveResolution X).minusSingleReaderIso_coefficient_naturality F α p

end CategoryTheory.NatTrans
