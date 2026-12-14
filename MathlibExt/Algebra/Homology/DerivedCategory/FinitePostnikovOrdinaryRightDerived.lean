/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikovSingle
public import MathlibExt.Algebra.Homology.Embedding.MapExtendIso
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# The ordinary right-derived E₂ readout of finite Postnikov intervals

An arbitrary native injective resolution, extended by zero into integer
degrees, computes `R⁺F` of a singleton. The comparison retains its actual
augmentation and the original Nat-indexed computing Iso. Together with the
normalized adjacent-interval model, this identifies page two with
`R^pF(H^q(X))` for every `p : ℕ` and `q : ℤ`. Negative first-degree terms vanish.
The functor `F` is only additive; no unbounded derived target or convergence
assertion is part of this construction.
-/

@[expose] public section

namespace DerivedCategory.FinitePostnikov

open CategoryTheory Category Limits HomologicalComplex ComplexShape.Embedding

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The singleton cochain model in degree zero. -/
noncomputable def singleZeroModel (Y : C) : CochainComplex.Plus C :=
  ⟨(HomologicalComplex.single C (.up ℤ) 0).obj Y, ⟨0, inferInstance⟩⟩

/-- The actual Nat-indexed injective resolution extended into integer degrees. -/
noncomputable def extendedResolution {Y : C} (J : InjectiveResolution Y) :
    CochainComplex.Plus C := ⟨J.cocomplex.extend embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- The integer augmentation is the original augmentation extended by zero,
with the native single-complex comparison on its source. -/
noncomputable def resolutionAugmentation {Y : C} (J : InjectiveResolution Y) :
    (singleZeroModel Y).obj ⟶ (extendedResolution J).obj :=
  (HomologicalComplex.extendSingleIso embeddingUpNat Y (0 : ℕ) (0 : ℤ) rfl).inv ≫
    HomologicalComplex.extendMap J.ι embeddingUpNat

instance {Y : C} (J : InjectiveResolution Y) : QuasiIso (resolutionAugmentation J) := by
  haveI : QuasiIso (HomologicalComplex.extendMap J.ι embeddingUpNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff J.ι embeddingUpNat).mpr inferInstance
  dsimp only [resolutionAugmentation]
  infer_instance

/-- The original augmentation becomes an Iso in the bounded-below derived category. -/
noncomputable def singleToResolutionIso (Y : C) (J : InjectiveResolution Y) :
    (DerivedCategory.Plus.singleFunctor C 0).obj Y ≅
      DerivedCategory.Plus.Q.obj (extendedResolution J) := by
  let φ : singleZeroModel Y ⟶ extendedResolution J :=
    ObjectProperty.homMk (resolutionAugmentation J)
  letI : IsIso (DerivedCategory.Plus.Q.map φ) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) φ
      (by change QuasiIso (resolutionAugmentation J); infer_instance)
  exact ObjectProperty.isoMk (Iso.refl _) ≪≫ asIso (DerivedCategory.Plus.Q.map φ)

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- The native derived unit is invertible on every bounded-below complex
whose actual terms are injective. -/
lemma injectiveModelUnit_isIso (K : CochainComplex.Plus C)
    [∀ n : ℤ, Injective (K.obj.X n)] : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  simp only [F.rightDerivedFunctorPlusUnit_app]
  infer_instance

/-- Computing `R⁺F` of a singleton with an arbitrary actual injective resolution. -/
noncomputable def singleZeroComputingIso (Y : C) (J : InjectiveResolution Y) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj Y) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj (extendedResolution J)) := by
  letI := injectiveModelUnit_isIso F (extendedResolution J)
  exact F.rightDerivedFunctorPlus.mapIso (singleToResolutionIso Y J) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app (extendedResolution J))).symm

/-- The degree-`p` singleton readout is the original ordinary `R^pF(Y)`.
The source resolution is arbitrary, rather than an assumed computing model. -/
noncomputable def singleZeroRightDerivedIso (Y : C) (J : InjectiveResolution Y) (p : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj Y)) ≅
        (F.rightDerived p).obj Y :=
  (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).mapIso (singleZeroComputingIso F Y J) ≪≫
    (homologyFunctorFactors D (p : ℤ)).app
      ((F.mapCochainComplexPlus.obj (extendedResolution J)).obj) ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) (p : ℤ)).mapIso
      (F.mapExtendIso J.cocomplex embeddingUpNat) ≪≫
    ((F.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).extendHomologyIso
      embeddingUpNat (j := p) (j' := (p : ℤ)) rfl ≪≫
    (J.isoRightDerivedObj F p).symm

/-- Shifting the actual singleton and its derived image retains total degree
`p+q` while the ordinary derived-functor degree remains `p`. -/
noncomputable def singleRightDerivedIso (Y : C) (p : ℕ) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D ((p : ℤ) + q)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C q).obj Y)) ≅
        (F.rightDerived p).obj Y := by
  let s := ((DerivedCategory.Plus.singleFunctors C).shiftIso (-q) q 0 (by omega)).symm.app Y
  let e := F.rightDerivedFunctorPlus.mapIso s ≪≫
    (F.rightDerivedFunctorPlus.commShiftIso (-q)).app
      ((DerivedCategory.Plus.singleFunctor C 0).obj Y)
  exact (DerivedCategory.Plus.homologyFunctor D ((p : ℤ) + q)).mapIso e ≪≫
    ((DerivedCategory.Plus.homologyFunctor D 0).shiftIso (-q) ((p : ℤ) + q)
      (p : ℤ) (by omega)).app
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj Y)) ≪≫
    singleZeroRightDerivedIso F Y (injectiveResolution Y) p

/-- The ordinary E₂ term uses the original cohomology object of an arbitrary,
possibly unbounded, derived object. -/
noncomputable def pageTwoRightDerivedIso (X : DerivedCategory C) (p : ℕ) (q : ℤ) :
    ((spectralSequence F X).page 2).X ((p : ℤ), q) ≅
      (F.rightDerived p).obj ((homologyFunctor C q).obj X) :=
  pageTwoIso F X ((p : ℤ), q) ≪≫
    (DerivedCategory.Plus.homologyFunctor D ((p : ℤ) + q)).mapIso
      (F.rightDerivedFunctorPlus.mapIso (intervalIsoToSingle X q)) ≪≫
    singleRightDerivedIso F ((homologyFunctor C q).obj X) p q

/-- For an arbitrary original cochain complex, the same page-two reader
uses its original degree-`q` homology object. -/
noncomputable def pageTwoRightDerivedComplexIso (A : CochainComplex C ℤ) (p : ℕ) (q : ℤ) :
    ((spectralSequence F (DerivedCategory.Q.obj A)).page 2).X ((p : ℤ), q) ≅
      (F.rightDerived p).obj (A.homology q) :=
  pageTwoRightDerivedIso F (DerivedCategory.Q.obj A) p q ≪≫
    (F.rightDerived p).mapIso ((homologyFunctorFactors C q).app A)

private lemma map_strictGE {E G : Type*} [Category* E] [Category* G]
    [HasZeroMorphisms E] [HasZeroMorphisms G]
    (L : E ⥤ G) [L.PreservesZeroMorphisms] (K : CochainComplex.Plus E) (n : ℤ)
    [K.obj.IsStrictlyGE n] : (L.mapCochainComplexPlus.obj K).obj.IsStrictlyGE n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (L.obj (K.obj.X i)) = 0
  rw [← L.map_id, (K.obj.isZero_of_isStrictlyGE n i hi).eq_of_src (𝟙 _) 0, L.map_zero]

/-- The bounded-below right derived functor preserves an earned lower
cohomological bound, without an exactness assumption on `F`. -/
lemma rightDerivedFunctorPlus_isGE (K : DerivedCategory.Plus C) (n : ℤ) [K.IsGE n] :
    (F.rightDerivedFunctorPlus.obj K).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
  letI := hL
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  letI : M.obj.IsStrictlyGE n := map_strictGE (InjectiveObject.ι C) L n
  letI : (F.mapCochainComplexPlus.obj M).obj.IsStrictlyGE n := map_strictGE F M n
  haveI : (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj M)).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj ((F.mapCochainComplexPlus.obj M).obj)).IsGE n
    infer_instance
  let eD := (asIso (F.rightDerivedFunctorPlusUnit.app M)) ≪≫
    F.rightDerivedFunctorPlus.mapIso e
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso eD n

/-- Negative first-degree terms of the actual finite-Postnikov E₂ sequence vanish. -/
lemma isZero_pageTwo_of_negative (X : DerivedCategory C) (p q : ℤ) (hp : p < 0) :
    IsZero (((spectralSequence F X).page 2).X (p, q)) := by
  letI := rightDerivedFunctorPlus_isGE F ((intervalFunctor q (q + 1)).obj X) q
  exact (DerivedCategory.Plus.isZero_homology_of_isGE _ q (p + q) (by omega)).of_iso
    (pageTwoIso F X (p, q))

/-- The ordinary E₂ identification in every integer bidegree, using the
zero object for negative ordinary derived-functor degrees. -/
noncomputable def pageTwoRightDerivedIntIso (X : DerivedCategory C) (p q : ℤ) :
    ((spectralSequence F X).page 2).X (p, q) ≅
      if 0 ≤ p then (F.rightDerived p.toNat).obj ((homologyFunctor C q).obj X) else 0 := by
  by_cases hp : 0 ≤ p
  · rw [if_pos hp]
    have h : (p.toNat : ℤ) = p := by omega
    simpa only [h] using pageTwoRightDerivedIso F X p.toNat q
  · rw [if_neg hp]
    exact (isZero_pageTwo_of_negative F X p q (by omega)).isoZero

end DerivedCategory.FinitePostnikov
