/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.MapFunctorOppositeComposition
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovExactOppositeTargetTests
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-!
# Forgetting and recovering integer coefficients in the opposite chart

The integer-module forgetful functor and its inverse equivalence transport
the same residue-four full spectral sequence successively. The composite
opposite comparison retains the original coefficient-two map, both page-chart
directions and the second-to-third-page homology equation.

The inverse equivalence may choose different carriers. Its canonical unit
returns the transported reader to the original integer module, where the
original integer generator still has nonzero residue-two readout.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovOppositeComposition

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovOpposite
open MathlibExtTest.FinitePostnikovSpectralObjectOpposite
open MathlibExtTest.FinitePostnikovFullDuality

local instance source_derivedCategory : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance target_derivedCategory : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- Forget the integer action using the native equivalence to abelian groups. -/
abbrev T := MathlibExtTest.FinitePostnikovExactOppositeTarget.U

/-- Recover integer-module structure through the inverse of that equivalence. -/
abbrev U : AddCommGrpCat.{0} ⥤ D := T.asEquivalence.inverse

local instance forgetTarget_additive : T.Additive := inferInstance
local instance forgetTarget_finiteLimits : PreservesFiniteLimits T := inferInstance
local instance forgetTarget_finiteColimits : PreservesFiniteColimits T := inferInstance
local instance returnTarget_additive : U.Additive := inferInstance
local instance returnTarget_finiteLimits : PreservesFiniteLimits U := inferInstance
local instance returnTarget_finiteColimits : PreservesFiniteColimits U := inferInstance

/-- Finite exactness preserves the homology of every original page complex. -/
local instance clientTarget_preservesHomology
    {B E : Type*} [Category* B] [Abelian B] [Category* E] [Abelian E]
    (V : B ⥤ E) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
    V.PreservesHomology :=
  ((Functor.exact_tfae V).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Opposite target functors preserve finite limits by duality. -/
local instance clientTargetOp_finiteLimits
    {B E : Type*} [Category* B] [Category* E]
    (V : B ⥤ E) [PreservesFiniteColimits V] : PreservesFiniteLimits V.op :=
  preservesFiniteLimits_op V

/-- Opposite target functors preserve finite colimits by duality. -/
local instance clientTargetOp_finiteColimits
    {B E : Type*} [Category* B] [Category* E]
    (V : B ⥤ E) [PreservesFiniteLimits V] : PreservesFiniteColimits V.op :=
  preservesFiniteColimits_op V

/-- The reversed original sequence after forgetting and recovering coefficients. -/
abbrev beforeSequence := U.op.mapSpectralSequence
  MathlibExtTest.FinitePostnikovExactOppositeTarget.beforeSequence

/-- Successive target transport of the original sequence, followed by opposite. -/
abbrev afterSequence := (U.mapSpectralSequence (T.mapSpectralSequence
  (I.spectralSequence data))).op

/-- The original forgetful comparison followed by the inverse-equivalence
opposite comparison is an isomorphism of full spectral sequences. -/
abbrev comparison : beforeSequence ≅ afterSequence :=
  (U.op.mapSpectralSequenceFunctor.mapIso
    MathlibExtTest.FinitePostnikovExactOppositeTarget.comparison) ≪≫
      U.mapSpectralSequenceOpIso (T.mapSpectralSequence (I.spectralSequence data))

/-- The same noninvertible coefficient-two full map after both target functors. -/
abbrev beforeTwo := U.op.mapSpectralSequenceHom
  MathlibExtTest.FinitePostnikovExactOppositeTarget.beforeTwo

/-- Successive target comparison agrees with the original full spectral-object
chart for the composite, through its two canonical composition comparisons. -/
theorem actual_full_composition : comparison.hom =
    ((Functor.mapSpectralSequenceCompIso T.op U.op nativeOpSequence).hom ≫
      ((((T ⋙ U).op.mapSpectralObjectSpectralSequenceIso I.op data.op).hom ≫
        (CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso data
          ((T ⋙ U).mapSpectralObject I)).hom) ≫
        CategoryTheory.SpectralSequence.opMap
          ((T ⋙ U).mapSpectralObjectSpectralSequenceIso I data).hom)) ≫
      CategoryTheory.SpectralSequence.opMap
        (Functor.mapSpectralSequenceCompIso T U (I.spectralSequence data)).hom := by
  change U.op.mapSpectralSequenceHom
      (T.op.mapSpectralSequenceHom fullIso.hom ≫
        (T.mapSpectralSequenceOpIso (I.spectralSequence data)).hom) ≫ _ = _
  rw [Functor.mapSpectralSequenceHom_comp]
  exact CategoryTheory.Abelian.SpectralObject.mapSpectralObject_opFullChart_comp T U data I

/-- The original coefficient-two action commutes with the successive full
comparison without requiring invertibility of the coefficient transformation. -/
theorem actual_two_naturality : beforeTwo ≫ comparison.hom = comparison.hom ≫
    CategoryTheory.SpectralSequence.opMap
      (U.mapSpectralSequenceHom (T.mapSpectralSequenceHom (full 2))) := by
  change U.op.mapSpectralSequenceHom
      MathlibExtTest.FinitePostnikovExactOppositeTarget.beforeTwo ≫
    (U.op.mapSpectralSequenceHom
      MathlibExtTest.FinitePostnikovExactOppositeTarget.comparison.hom ≫ _) = _
  rw [← Category.assoc, ← Functor.mapSpectralSequenceHom_comp,
    MathlibExtTest.FinitePostnikovExactOppositeTarget.actual_two_naturality,
    Functor.mapSpectralSequenceHom_comp, Category.assoc]
  change U.op.mapSpectralSequenceHom
      MathlibExtTest.FinitePostnikovExactOppositeTarget.comparison.hom ≫
    (U.op.mapSpectralSequenceHom (CategoryTheory.SpectralSequence.opMap
      (T.mapSpectralSequenceHom (full 2))) ≫ _) = _
  rw [Functor.mapSpectralSequenceOpIso_naturality, ← Category.assoc]

/-- The forward second-page component is the inverse-equivalence image of
the original forgetful page comparison. -/
theorem comparison_hom_f : (comparison.hom.hom 2).f (0, 0) = U.op.map
    ((MathlibExtTest.FinitePostnikovExactOppositeTarget.comparison.hom.hom 2).f (0, 0)) := by
  change U.op.map _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The inverse second-page component retains the same original inverse chart. -/
theorem comparison_inv_f : (comparison.inv.hom 2).f (0, 0) = U.op.map
    ((MathlibExtTest.FinitePostnikovExactOppositeTarget.comparison.inv.hom 2).f (0, 0)) := by
  change 𝟙 _ ≫ U.op.map _ = _
  exact Category.id_comp _

/-- The original generator and reader pass through both comparison directions
and the same actual coefficient-two page action after the two target functors. -/
def returnedReadout : Opposite.op (U.obj (T.obj (F.obj M))) ⟶
    Opposite.op (U.obj (T.obj (ModuleCat.of ℤ ℤ))) :=
  U.op.map (T.op.map pageReader.op) ≫ (comparison.inv.hom 2).f (0, 0) ≫
    (beforeTwo.hom 2).f (0, 0) ≫ (comparison.hom.hom 2).f (0, 0) ≫
      U.op.map (T.op.map rawClass.op)

/-- This reader is exactly the image of the original forgetful reader. -/
theorem returnedReadout_eq : returnedReadout =
    U.op.map MathlibExtTest.FinitePostnikovExactOppositeTarget.targetReadout := by
  simp only [returnedReadout, comparison_hom_f, comparison_inv_f, beforeTwo,
    Functor.mapSpectralSequenceHom_hom, Functor.mapHomologicalComplex_map_f,
    MathlibExtTest.FinitePostnikovExactOppositeTarget.targetReadout, ← U.op.map_comp]

/-- The canonical unit of the integer-module equivalence identifies the
original modules with the modules recovered after the two functors. -/
abbrev returnUnit : 𝟭 D ≅ T ⋙ U := T.asEquivalence.unitIso

/-- Transport the returned reader to the original modules through the actual
unit components, without identifying the chosen inverse carriers definitionally. -/
def originalReadout : ModuleCat.of ℤ ℤ ⟶ F.obj M :=
  (returnUnit.app (ModuleCat.of ℤ ℤ)).hom ≫ returnedReadout.unop ≫
    (returnUnit.app (F.obj M)).inv

/-- Naturality of the canonical unit gives the unchanged original readout arrow. -/
theorem originalReadout_eq : originalReadout = fullReadout.unop := by
  unfold originalReadout
  rw [returnedReadout_eq, MathlibExtTest.FinitePostnikovExactOppositeTarget.targetReadout_eq]
  change (returnUnit.app (ModuleCat.of ℤ ℤ)).hom ≫ (T ⋙ U).map fullReadout.unop ≫
    (returnUnit.app (F.obj M)).inv = fullReadout.unop
  have h := returnUnit.hom.naturality fullReadout.unop
  change fullReadout.unop ≫ (returnUnit.app (F.obj M)).hom =
    (returnUnit.app (ModuleCat.of ℤ ℤ)).hom ≫ (T ⋙ U).map fullReadout.unop at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original integer generator still has residue-two readout. -/
theorem originalReadout_two : originalReadout.hom 1 = (2 : R) := by
  rw [originalReadout_eq]
  exact fullReadout_two

/-- The actual returned full-chart reader is nonzero. -/
theorem returnedReadout_ne_zero : returnedReadout ≠ 0 := by
  intro h
  have hu : returnedReadout.unop = 0 :=
    congrArg (fun k : Opposite.op (U.obj (T.obj (F.obj M))) ⟶
      Opposite.op (U.obj (T.obj (ModuleCat.of ℤ ℤ))) => k.unop) h
  have hz : originalReadout = 0 := by
    simp only [originalReadout, hu, comp_zero, zero_comp]
  have hx := originalReadout_two
  rw [hz] at hx
  exact (by decide : (0 : R) ≠ 2) hx

/-- Both target functors retain the native second-to-third-page successor square. -/
theorem comparison_two_three (pq : ℤ × ℤ) :
    homologyMap (comparison.hom.hom 2) pq ≫ (afterSequence.iso 2 3 pq).hom =
      (beforeSequence.iso 2 3 pq).hom ≫ (comparison.hom.hom 3).f pq :=
  comparison.hom.comm 2 3 pq

end MathlibExtTest.FinitePostnikovOppositeComposition
