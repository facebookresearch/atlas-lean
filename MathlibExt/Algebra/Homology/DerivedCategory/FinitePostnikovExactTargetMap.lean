/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorHom
public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikovCoefficientSpectralSequence

/-!
# Target transport of Postnikov coefficient maps

An exact additive target functor maps the full Postnikov coefficient morphism.
The transported E₂ chart takes values in `T(R^pF(H^q(X)))` and preserves the
coefficient-naturality square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.FinitePostnikov

variable {C D E : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C]
  [Category* E] [Abelian E]
  (T : D ⥤ E) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

local instance target_preservesHomology : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

private theorem coefficientSpectralSequenceMap_eq_original
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (X : DerivedCategory C) :
    coefficientSpectralSequenceMap α X =
      (cohomologyCoefficientMap α X).spectralSequenceMap
        CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  simpa only [CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_hom] using
    coefficientSpectralSequenceMap_hom α X r hr

/-- Exact target transport of the full finite-Postnikov coefficient map
commutes with the whole-sequence comparison isomorphisms. -/
@[reassoc]
theorem coefficientSpectralSequenceMap_exactTarget
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (X : DerivedCategory C) :
    T.mapSpectralSequenceHom (coefficientSpectralSequenceMap α X) ≫
        (T.mapSpectralObjectSpectralSequenceIso ((cohomologyFunctor G).obj X)
          CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt).hom =
      (T.mapSpectralObjectSpectralSequenceIso ((cohomologyFunctor F).obj X)
          CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt).hom ≫
        (T.mapSpectralObjectHom (cohomologyCoefficientMap α X)).spectralSequenceMap
          CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt := by
  rw [coefficientSpectralSequenceMap_eq_original]
  exact T.mapSpectralObjectSpectralSequenceIso_full_naturality
    CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt
    (cohomologyCoefficientMap α X)

/-- The transported E₂ term is canonically identified with the target
functor applied to the ordinary right-derived term. -/
def exactTargetOrdinaryIso (F : C ⥤ D) [F.Additive]
    (X : DerivedCategory C) (p : ℕ) (q : ℤ) :
    (((T.mapSpectralObject ((cohomologyFunctor F).obj X)).spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt).page 2).X ((p : ℤ), q) ≅
        T.obj ((F.rightDerived p).obj ((homologyFunctor C q).obj X)) :=
  (HomologicalComplex.Hom.isoApp
    (T.mapSpectralObjectSpectralSequencePageIso ((cohomologyFunctor F).obj X)
      CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt 2 (le_refl _))
    ((p : ℤ), q)).symm ≪≫ T.mapIso (pageTwoRightDerivedIso F X p q)

/-- The transported ordinary E₂ chart is natural for the mapped
coefficient morphism, with the target image of the ordinary coefficient map. -/
@[reassoc]
theorem exactTargetOrdinaryIso_coefficient
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (X : DerivedCategory C) (p : ℕ) (q : ℤ) :
    (((T.mapSpectralObjectHom (cohomologyCoefficientMap α X)).spectralSequenceMap
      CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt).hom 2).f ((p : ℤ), q) ≫
        (exactTargetOrdinaryIso T G X p q).hom =
      (exactTargetOrdinaryIso T F X p q).hom ≫
        T.map ((α.rightDerived p).app ((homologyFunctor C q).obj X)) := by
  let eF := HomologicalComplex.Hom.isoApp
    (T.mapSpectralObjectSpectralSequencePageIso ((cohomologyFunctor F).obj X)
      CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt 2 (le_refl _)) ((p : ℤ), q)
  let eG := HomologicalComplex.Hom.isoApp
    (T.mapSpectralObjectSpectralSequencePageIso ((cohomologyFunctor G).obj X)
      CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt 2 (le_refl _)) ((p : ℤ), q)
  have hP : T.map (((coefficientSpectralSequenceMap α X).hom 2).f ((p : ℤ), q)) ≫ eG.hom =
      eF.hom ≫
        (((T.mapSpectralObjectHom (cohomologyCoefficientMap α X)).spectralSequenceMap
          CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt).hom 2).f ((p : ℤ), q) := by
    have h := congrArg (fun φ => (φ.hom 2).f ((p : ℤ), q))
      (coefficientSpectralSequenceMap_exactTarget T α X)
    simpa only [CategoryTheory.SpectralSequence.comp_hom, HomologicalComplex.comp_f,
      Functor.mapSpectralSequenceHom_hom, Functor.mapHomologicalComplex_map_f,
      Functor.mapSpectralObjectSpectralSequenceIso_hom_hom, eF, eG,
      HomologicalComplex.Hom.isoApp] using h
  have hO := congrArg T.map (coefficientSpectralSequenceMap_ordinary α X p q)
  simp only [Functor.map_comp] at hO
  apply (cancel_epi eF.hom).1
  simp only [exactTargetOrdinaryIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% hP, Iso.hom_inv_id_assoc]
  exact hO

end DerivedCategory.FinitePostnikov
