/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikovExactTargetMap
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovFullCoefficientTests
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-!
# Forgetting integer coefficients in a Postnikov spectral sequence

The equivalence from integer modules to additive groups transports the
coefficient spectral-sequence morphism and its E₂ reader. The residue-four
class keeps readout one, and coefficient two has nonzero readout two.
The ordinary target is the underlying group of `R⁰F(H⁰(A))`; both sequence
presentations satisfy the second-to-third-page homology equation.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovForgetTarget

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- The integer-module/additive-group equivalence functor. -/
abbrev T : D ⥤ AddCommGrpCat.{0} := forget₂ D AddCommGrpCat.{0}

local instance : T.Additive := inferInstance
local instance : PreservesFiniteLimits T := inferInstance
local instance : PreservesFiniteColimits T := inferInstance
local instance : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

abbrev recipe := CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt

/-- The sequence with its pages and successor Isos transported by forgetting. -/
abbrev mappedSequence := T.mapSpectralSequence (spectralSequence F A)

/-- The sequence of the same cohomological spectral object after forgetting. -/
abbrev targetSequence := (T.mapSpectralObject I).spectralSequence recipe

/-- The whole-sequence comparison between the two target presentations. -/
abbrev sequenceIso : mappedSequence ≅ targetSequence :=
  T.mapSpectralObjectSpectralSequenceIso I recipe

/-- The full coefficient morphism is mapped through the exact target functor. -/
def mappedFull (n : ℕ) : mappedSequence ⟶ mappedSequence := T.mapSpectralSequenceHom (full n)

/-- The full coefficient map on the transported spectral object. -/
def targetFull (n : ℕ) : targetSequence ⟶ targetSequence :=
  (T.mapSpectralObjectHom (cohomologyCoefficientMap (coefficient n) A)).spectralSequenceMap recipe

/-- The full coefficient map commutes with the whole-sequence target comparison. -/
theorem full_transport (n : ℕ) : mappedFull n ≫ sequenceIso.hom = sequenceIso.hom ≫ targetFull n :=
  coefficientSpectralSequenceMap_exactTarget T (coefficient n) A

/-- The second-page object comparison at the `(0,0)` position. -/
abbrev pageIso : T.obj (((spectralSequence F A).page 2).X (0, 0)) ≅
    (targetSequence.page 2).X (0, 0) :=
  HomologicalComplex.Hom.isoApp
    (T.mapSpectralObjectSpectralSequencePageIso I recipe 2 (le_refl _)) (0, 0)

/-- The same class viewed in the underlying additive group. -/
def sourceClass : T.obj (((spectralSequence F A).page 2).X (0, 0)) := pageClass

/-- The class transported through the target-page comparison. -/
def targetClass : (targetSequence.page 2).X (0, 0) := pageIso.hom.hom sourceClass

/-- The transported reader uses the inverse page comparison and the detector. -/
def targetReader : (targetSequence.page 2).X (0, 0) ⟶ T.obj (F.obj M) :=
  pageIso.inv ≫ T.map pageReader

private theorem page_reader : pageIso.hom ≫ targetReader = T.map pageReader := by
  simp only [targetReader, Category.assoc, Iso.hom_inv_id_assoc]

/-- The transported class has the unchanged residue readout one. -/
theorem targetClass_read : targetReader.hom targetClass = (1 : R) := by
  have h := ConcreteCategory.congr_hom page_reader sourceClass
  calc
    _ = (T.map pageReader).hom sourceClass := by
      simpa only [targetClass, AddCommGrpCat.comp_apply] using h
    _ = (1 : R) := pageClass_read

private theorem page_transport (n : ℕ) :
    T.map (((full n).hom 2).f (0, 0)) ≫ pageIso.hom =
      pageIso.hom ≫ ((targetFull n).hom 2).f (0, 0) := by
  have h := congrArg (fun φ => (φ.hom 2).f (0, 0)) (full_transport n)
  simpa only [CategoryTheory.SpectralSequence.comp_hom, HomologicalComplex.comp_f,
    Functor.mapSpectralSequenceHom_hom, Functor.mapHomologicalComplex_map_f,
    Functor.mapSpectralObjectSpectralSequenceIso_hom_hom, mappedFull, sequenceIso,
    pageIso, HomologicalComplex.Hom.isoApp] using h

private theorem target_action_reader (n : ℕ) :
    pageIso.hom ≫ ((targetFull n).hom 2).f (0, 0) ≫ targetReader =
      T.map (((full n).hom 2).f (0, 0) ≫ pageReader) := by
  simp only [targetReader, Category.assoc]
  rw [← reassoc_of% page_transport n, Iso.hom_inv_id_assoc, ← T.map_comp]

/-- Every transported coefficient action has the same scalar readout. -/
theorem targetFull_read (n : ℕ) :
    targetReader.hom ((((targetFull n).hom 2).f (0, 0)).hom targetClass) = (n : R) := by
  have h := ConcreteCategory.congr_hom (target_action_reader n) sourceClass
  calc
    _ = (T.map (((full n).hom 2).f (0, 0) ≫ pageReader)).hom sourceClass := by
      simpa only [targetClass, AddCommGrpCat.comp_apply] using h
    _ = (n : R) := full_class_read n

/-- The transported class is nonzero. -/
theorem targetClass_ne_zero : targetClass ≠ 0 := by
  intro h
  have hx := targetClass_read
  rw [h, map_zero] at hx
  exact (by decide : (0 : R) ≠ 1) hx

/-- Coefficient two has nonzero readout two after the target transport. -/
theorem targetFull_two_read :
    targetReader.hom ((((targetFull 2).hom 2).f (0, 0)).hom targetClass) = (2 : R) :=
  targetFull_read 2

/-- The transported doubled class remains nonzero in additive groups. -/
theorem targetFull_two_ne_zero : (((targetFull 2).hom 2).f (0, 0)).hom targetClass ≠ 0 := by
  intro h
  have hx := targetFull_two_read
  rw [h, map_zero] at hx
  exact (by decide : (0 : R) ≠ 2) hx

/-- The exact target ordinary term is the forgetful image of `R⁰F(H⁰(A))`. -/
abbrev targetOrdinaryTerm := T.obj ordinaryTerm

/-- The same ordinary class in the underlying additive group. -/
def targetOrdinaryClass : targetOrdinaryTerm := ordinaryClass
/-- The ordinary detector is mapped by the forgetful functor. -/
def targetOrdinaryReader : targetOrdinaryTerm ⟶ T.obj (F.obj M) := T.map ordinaryReader
/-- The exact-target chart retains the ordinary derived term. -/
abbrev targetOrdinaryIso := exactTargetOrdinaryIso T F A 0 0

/-- The transported ordinary chart carries the transported raw class
to the same ordinary class in the additive-group target. -/
theorem targetOrdinaryIso_class : targetOrdinaryIso.hom.hom targetClass = targetOrdinaryClass := by
  have h : pageIso.hom ≫ targetOrdinaryIso.hom = T.map ordinaryIso.hom := by
    simp only [pageIso, targetOrdinaryIso, exactTargetOrdinaryIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  simpa only [targetClass, targetOrdinaryClass, ordinaryClass, AddCommGrpCat.comp_apply] using
    ConcreteCategory.congr_hom h sourceClass

/-- The ordinary target reader retains the readout one. -/
theorem targetOrdinaryClass_read : targetOrdinaryReader.hom targetOrdinaryClass = (1 : R) :=
  ordinaryClass_read

/-- The target image of the ordinary coefficient map has unchanged scalar readout. -/
theorem targetOrdinary_read (n : ℕ) :
    targetOrdinaryReader.hom ((T.map (((coefficient n).rightDerived 0).app
      ((DerivedCategory.homologyFunctor C 0).obj A))).hom targetOrdinaryClass) = (n : R) :=
  ordinary_coefficient_read n

/-- The new exact-target ordinary coefficient square is checked on this same concrete fixture. -/
theorem targetOrdinary_square (n : ℕ) :
    ((targetFull n).hom 2).f (0, 0) ≫ targetOrdinaryIso.hom =
      targetOrdinaryIso.hom ≫ T.map (((coefficient n).rightDerived 0).app
        ((DerivedCategory.homologyFunctor C 0).obj A)) :=
  exactTargetOrdinaryIso_coefficient T (coefficient n) A 0 0

/-- The doubled ordinary class stays nonzero after target forgetting. -/
theorem targetOrdinary_two_ne_zero :
    (T.map (((coefficient 2).rightDerived 0).app
      ((DerivedCategory.homologyFunctor C 0).obj A))).hom targetOrdinaryClass ≠ 0 := by
  intro h
  have hx := targetOrdinary_read 2
  rw [h, map_zero] at hx
  exact (by decide : (0 : R) ≠ 2) hx

/-- Mapping the full morphism retains its second-to-third-page square. -/
theorem mapped_successor_two :
    HomologicalComplex.homologyMap ((mappedFull 2).hom 2) (0, 0) ≫
        (mappedSequence.iso 2 3 (0, 0)).hom =
      (mappedSequence.iso 2 3 (0, 0)).hom ≫ ((mappedFull 2).hom 3).f (0, 0) :=
  (mappedFull 2).comm 2 3 (0, 0) rfl (by decide)

/-- The same coefficient-two map on the transported spectral object has the successor square. -/
theorem target_successor_two :
    HomologicalComplex.homologyMap ((targetFull 2).hom 2) (0, 0) ≫
        (targetSequence.iso 2 3 (0, 0)).hom =
      (targetSequence.iso 2 3 (0, 0)).hom ≫ ((targetFull 2).hom 3).f (0, 0) :=
  (targetFull 2).comm 2 3 (0, 0) rfl (by decide)

end MathlibExtTest.FinitePostnikovForgetTarget
