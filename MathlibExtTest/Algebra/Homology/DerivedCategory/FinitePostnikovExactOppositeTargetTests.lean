/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorOppositeDiagram
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovOppositeDiagramTests
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovForgetTargetTests

/-!
# Coefficient two and exact forgetful opposite transport

The original residue-four coefficient map is not invertible. Forgetting
integer-module structure transports its original full opposite chart through
both sides of the exact Φ/χ/κ square. The same class reader has value two and
remains nonzero.

The full comparison retains the second-to-third-page successor equation.
Its coefficient-two naturality also assembles over arbitrary constant
indexed diagrams of the original full spectral sequence.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovExactOppositeTarget

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovOpposite
open MathlibExtTest.FinitePostnikovSpectralObjectOpposite
open MathlibExtTest.FinitePostnikovFullDuality

local instance source_derivedCategory : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance target_derivedCategory : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- The same native integer-module forgetful functor lands in abelian groups. -/
abbrev U := MathlibExtTest.FinitePostnikovForgetTarget.T

local instance exactTarget_additive : U.Additive := inferInstance
local instance exactTarget_finiteLimits : PreservesFiniteLimits U := inferInstance
local instance exactTarget_finiteColimits : PreservesFiniteColimits U := inferInstance
local instance exactTarget_faithful : U.Faithful := inferInstance
local instance exactTarget_preservesHomology : U.PreservesHomology :=
  ((Functor.exact_tfae U).out 4 3).mp ⟨inferInstance, inferInstance⟩
local instance exactTargetOp_finiteLimits : PreservesFiniteLimits U.op :=
  preservesFiniteLimits_op U
local instance exactTargetOp_finiteColimits : PreservesFiniteColimits U.op :=
  preservesFiniteColimits_op U
local instance exactTargetOp_preservesHomology : U.op.PreservesHomology :=
  ((Functor.exact_tfae U.op).out 4 3).mp ⟨inferInstance, inferInstance⟩
local instance exactTargetOp_faithful : U.op.Faithful := inferInstance

/-- The original coefficient-two transformation cannot be invertible:
its component on the residue-four module kills the nonzero element two. -/
theorem coefficient_two_not_isIso : ¬ IsIso (coefficient 2) := by
  intro h
  letI : IsIso (coefficient 2) := h
  let f := (coefficient 2).app M
  have hzero : f.hom (2 : R) = 0 := by
    change (2 : ℕ) • (2 : R) = 0
    norm_num
  have hx := ConcreteCategory.congr_hom (IsIso.hom_inv_id f) (2 : R)
  have hi : (inv f).hom (f.hom (2 : R)) = (2 : R) := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using hx
  rw [hzero, map_zero] at hi
  exact (by decide : (0 : R) ≠ 2) hi

/-- Forget the original reversed full sequence. -/
abbrev beforeSequence := U.op.mapSpectralSequence nativeOpSequence

/-- Map the original full sequence first and then take opposite. -/
abbrev afterSequence := (U.mapSpectralSequence (I.spectralSequence data)).op

/-- The full comparison uses the mapped original chart followed by actual κ. -/
abbrev comparison : beforeSequence ≅ afterSequence :=
  (U.op.mapSpectralSequenceFunctor.mapIso fullIso) ≪≫
    U.mapSpectralSequenceOpIso (I.spectralSequence data)

/-- The actual coefficient-two full map is mapped by the opposite forgetful functor. -/
abbrev beforeTwo := U.op.mapSpectralSequenceHom (nativeFull 2)

/-- The two exact Φ/χ/κ routes are the same actual full sequence morphism. -/
theorem actual_full_target_square :
    ((U.op.mapSpectralObjectSpectralSequenceIso I.op data.op).hom ≫
        (CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso data
          (U.mapSpectralObject I)).hom) ≫
      CategoryTheory.SpectralSequence.opMap ((U.mapSpectralObjectSpectralSequenceIso I data).hom) =
        comparison.hom := by
  exact CategoryTheory.Abelian.SpectralObject.mapSpectralObject_opFullChart U data I

/-- Coefficient two commutes with the same mapped full chart and κ comparison. -/
theorem actual_two_naturality :
    beforeTwo ≫ comparison.hom = comparison.hom ≫
      CategoryTheory.SpectralSequence.opMap (U.mapSpectralSequenceHom (full 2)) := by
  change U.op.mapSpectralSequenceHom (nativeFull 2) ≫
      (U.op.mapSpectralSequenceHom fullIso.hom ≫
        (U.mapSpectralSequenceOpIso (I.spectralSequence data)).hom) = _
  rw [← Category.assoc, ← Functor.mapSpectralSequenceHom_comp, full_two_square,
    Functor.mapSpectralSequenceHom_comp, Category.assoc]
  change U.op.mapSpectralSequenceHom fullIso.hom ≫
      (U.op.mapSpectralSequenceHom (CategoryTheory.SpectralSequence.opMap (full 2)) ≫ _) = _
  rw [Functor.mapSpectralSequenceOpIso_naturality, ← Category.assoc]

/-- Every forward second-page comparison is the mapped original page chart. -/
theorem comparison_hom_f :
    (comparison.hom.hom 2).f (0, 0) = U.op.map ((fullIso.hom.hom 2).f (0, 0)) := by
  change U.op.map ((fullIso.hom.hom 2).f (0, 0)) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The inverse comparison retains the mapped original inverse page chart. -/
theorem comparison_inv_f :
    (comparison.inv.hom 2).f (0, 0) = U.op.map ((fullIso.inv.hom 2).f (0, 0)) := by
  change 𝟙 _ ≫ U.op.map ((fullIso.inv.hom 2).f (0, 0)) = _
  exact Category.id_comp _

/-- The original reader and generator pass through both exact full comparison
directions and the mapped coefficient-two action. -/
def targetReadout :
    Opposite.op (U.obj (F.obj M)) ⟶ Opposite.op (U.obj (ModuleCat.of ℤ ℤ)) :=
  U.op.map pageReader.op ≫ (comparison.inv.hom 2).f (0, 0) ≫
    (beforeTwo.hom 2).f (0, 0) ≫ (comparison.hom.hom 2).f (0, 0) ≫ U.op.map rawClass.op

/-- The transported full-chart reader is the forgetful image of the original
full-chart reader, rather than an independently chosen detector. -/
theorem targetReadout_eq : targetReadout = U.op.map fullReadout := by
  simp only [targetReadout, comparison_hom_f, comparison_inv_f, beforeTwo,
    Functor.mapSpectralSequenceHom_hom, Functor.mapHomologicalComplex_map_f,
    fullReadout, ← U.op.map_comp]

/-- The original integer generator retains the nonzero residue-two value. -/
theorem targetReadout_two : targetReadout.unop.hom 1 = (2 : R) := by
  rw [targetReadout_eq]
  change fullReadout.unop.hom 1 = (2 : R)
  exact fullReadout_two

/-- The actual forgetful full-chart readout remains nonzero. -/
theorem targetReadout_ne_zero : targetReadout ≠ 0 := by
  intro h
  apply fullReadout_ne_zero
  apply U.op.map_injective
  rw [← targetReadout_eq, h, Functor.map_zero]

/-- The same exact comparison retains the native second-to-third-page equation. -/
theorem comparison_two_three (pq : ℤ × ℤ) :
    homologyMap (comparison.hom.hom 2) pq ≫ (afterSequence.iso 2 3 pq).hom =
      (beforeSequence.iso 2 3 pq).hom ≫ (comparison.hom.hom 3).f pq :=
  comparison.hom.comm 2 3 pq

variable {J : Type*} [Category* J]

/-- The arbitrary indexed family retains the original full sequence at each object. -/
abbrev fullFamily : J ⥤ CategoryTheory.SpectralSequence D _ 2 :=
  (Functor.const J).obj (I.spectralSequence data)

/-- The original nonidentity full coefficient map acts on every family object. -/
def familyTwo : fullFamily ⟶ fullFamily := (Functor.const J).map (full 2)

/-- Exact opposite target comparison commutes with the original full
coefficient-two transformation over any indexing category. -/
theorem family_two_square :
    Functor.whiskerRight
        (Functor.whiskerRight (NatTrans.op familyTwo)
          (CategoryTheory.SpectralSequence.opFunctor (C := D) (c := _) (r₀ := 2)))
        U.op.mapSpectralSequenceFunctor ≫ (U.mapSpectralSequenceOpDiagramIso fullFamily).hom =
      (U.mapSpectralSequenceOpDiagramIso fullFamily).hom ≫
        Functor.whiskerRight (NatTrans.op (Functor.whiskerRight familyTwo U.mapSpectralSequenceFunctor))
          (CategoryTheory.SpectralSequence.opFunctor (C := AddCommGrpCat.{0}) (c := _) (r₀ := 2)) :=
  U.mapSpectralSequenceOpDiagramIso_naturality familyTwo

end MathlibExtTest.FinitePostnikovExactOppositeTarget
