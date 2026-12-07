/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Mod.ExtensionOfScalarsCoherence
import MathlibExt.CategoryTheory.Monoidal.Mod.InternalHom
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
meta import Mathlib.Tactic.NormNum

/-!
# Free-module and extension-of-scalars coordinates with torsion coefficients

The ground ring is ℤ/6. Two is a nonzero coefficient, and multiplication
by three kills it. Raw pure tensors and `Mod.extendScalars` generators are formed
before the counit and the identity comparison for extension of scalars. Concrete
internal-Hom equalizers and their maps are constructed on the regular unit module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open MathlibExt.SpectraSource
open scoped TensorProduct CategoryTheory.MonObj

namespace FreeInductionTorsionTests

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev A : C := 𝟙_ C
private abbrev M : Mod C A := Mod.regular A

private instance unitModuleTwo : OfNat M.X 2 := by
  change OfNat R 2
  infer_instance
private abbrev F := freeMod A
private abbrev e : A ⊗ M.X ⟶ (F.obj M.X).X :=
  𝟙 (A ⊗ M.X)

private def rawWord : (F.obj M.X).X :=
  e.hom ((2 : R) ⊗ₜ[R] (1 : R))

private abbrev ε := (freeModAdjunction A).counit.app M

private lemma counit_value : ε.hom.hom rawWord = (2 : R) := by
  have h : ε.hom = M.mod.smul := by
    change ((freeModAdjunction A).counit.app M).hom = M.mod.smul
    rw [freeModAdjunction_counit_app, freeModDesc_hom, whiskerLeft_id, Category.id_comp]
  have hv := congrArg
    (fun f : (F.obj M.X).X ⟶ M.X => (f.hom rawWord : R)) h
  change (ε.hom.hom rawWord : R) =
    (TensorProduct.lid R R) ((2 : R) ⊗ₜ[R] (1 : R)) at hv
  have ht : (TensorProduct.lid R R) ((2 : R) ⊗ₜ[R] (1 : R)) = (2 : R) := by
    simpa only [smul_eq_mul, mul_one] using
      TensorProduct.lid_tmul (1 : R) (2 : R)
  exact hv.trans ht

private def twice : M ⟶ M :=
  Mod.Hom.mk' (ModuleCat.ofHom ((2 : R) • LinearMap.id)) (by
    change (λ_ M.X).hom ≫ ModuleCat.ofHom ((2 : R) • LinearMap.id) =
      (A ◁ ModuleCat.ofHom ((2 : R) • LinearMap.id)) ≫ (λ_ M.X).hom
    exact (leftUnitor_naturality _).symm)

private def three : M ⟶ M :=
  Mod.Hom.mk' (ModuleCat.ofHom ((3 : R) • LinearMap.id)) (by
    change (λ_ M.X).hom ≫ ModuleCat.ofHom ((3 : R) • LinearMap.id) =
      (A ◁ ModuleCat.ofHom ((3 : R) • LinearMap.id)) ≫ (λ_ M.X).hom
    exact (leftUnitor_naturality _).symm)

example : ε.hom.hom rawWord = (2 : R) := counit_value

example : rawWord ≠ 0 := by
  intro h
  let c : (F.obj M.X).X →ₗ[R] R := ε.hom.hom
  have hc : c rawWord = (2 : R) := counit_value
  have hz : c 0 = (0 : R) := c.map_zero
  have hv : (2 : R) = 0 := hc.symm.trans ((congrArg c h).trans hz)
  exact (by decide : (2 : R) ≠ 0) hv

example : twice.hom.hom (1 : R) = 2 := by
  change (2 : R) * 1 = 2
  exact mul_one _

example : three.hom.hom (twice.hom.hom (1 : R)) = 0 := by
  change (3 : R) * ((2 : R) * 1) = 0
  decide

example : twice ≠ 𝟙 M := by
  intro h
  have hv := congrArg (fun f : M ⟶ M => f.hom.hom (1 : R)) h
  change (2 : R) * 1 = 1 at hv
  exact (by decide : (2 : R) * 1 ≠ 1) hv

open CategoryTheory.Mod.ExtensionOfScalars

private instance moduleCoequalizers : HasCoequalizers (Mod C A) := by
  letI : HasColimitsOfSize.{0, 0} (Mod C A) := Mod.hasColimits A
  infer_instance

private def inductionWord : (object (𝟙 A) M).X :=
  (generator (𝟙 A) M).hom (2 : R)

private abbrev identityInduction := Mod.extendScalarsId (A := A)

private lemma induction_value :
    ((identityInduction.hom.app M).hom).hom inductionWord = (2 : R) := by
  have h := extendScalarsId_generator (C := C) (A := A) M
  have hv := congrArg (fun f : M.X ⟶ M.X => f.hom (2 : R)) h
  change ((identityInduction.hom.app M).hom).hom inductionWord = (2 : R) at hv
  exact hv

example : ((identityInduction.hom.app M).hom).hom inductionWord = (2 : R) :=
  induction_value

example : inductionWord ≠ 0 := by
  intro h
  let c : (object (𝟙 A) M).X →ₗ[R] R := ((identityInduction.hom.app M).hom).hom
  have hc : c inductionWord = (2 : R) := induction_value
  have hz : c 0 = (0 : R) := c.map_zero
  have hv : (2 : R) = 0 := hc.symm.trans ((congrArg c h).trans hz)
  exact (by decide : (2 : R) ≠ 0) hv

example : generator (𝟙 A) M ≫ ((Mod.extendScalars (𝟙 A)).map twice).hom =
    twice.hom ≫ generator (𝟙 A) M := generator_naturality (𝟙 A) twice

example : ((Mod.extendRestrictScalarsAdj (𝟙 A)).unit.app M).hom = generator (𝟙 A) M :=
  unit_hom (𝟙 A) M

example : π (𝟙 A) ((Mod.comap (𝟙 A)).obj M) ≫
    (Mod.extendRestrictScalarsAdj (𝟙 A)).counit.app M = ε := π_counit (𝟙 A) M

private abbrev commA : CommMon C := CommMon.trivial C

private abbrev H := (Mod.internalHomToTarget commA M).obj M

example : Mod.ihomι M M ≫ Mod.ihomPrecomp M M =
    Mod.ihomι M M ≫ Mod.ihomPostcomp M M :=
  Mod.ihomι_condition M M

example : IsLimit (Fork.ofι (Mod.ihomι M M)
    (Mod.ihomι_condition M M)) := Mod.ihomIsLimit M M

example : ((Mod.internalHomToTarget commA M).map twice).hom ≫ Mod.ihomι M M =
    Mod.ihomι M M ≫ (ihom M.X).map twice.hom :=
  Mod.ihom_map_comp_ihomι M twice


-- The tensor–Hom adjunction supplies preservation in the coefficient category.
private instance tensorPreservesColimits :
    PreservesColimitsOfSize.{0, 0} (tensorLeft A) :=
  (CategoryTheory.ihom.adjunction A).leftAdjoint_preservesColimits

private instance tensorPreservesReflexiveCoequalizers :
    CategoryTheory.Monad.PreservesColimitOfIsReflexivePair (tensorLeft A) where
  out := fun {_X _Y} _f _g _ => inferInstance

-- Form both quotients from the raw tensor, before applying their comparison.
private def moduleProjectionWord : (object (𝟙 A) M).X :=
  (π (𝟙 A) M).hom.hom rawWord

private def relativeWord : relativeTensorCarrier (C := C) (𝟙 A) M :=
  (relativeTensorπ (𝟙 A) M).hom ((2 : R) ⊗ₜ[R] (1 : R))

private lemma projection_comparison :
    (carrierIso (𝟙 A) M).hom.hom moduleProjectionWord = relativeWord := by
  have h := π_carrierIso (𝟙 A) M
  have hv := congrArg
    (fun f : (F.obj M.X).X ⟶ relativeTensorCarrier (C := C) (𝟙 A) M => f.hom rawWord) h
  change (carrierIso (𝟙 A) M).hom.hom moduleProjectionWord = relativeWord at hv
  exact hv

-- A native identity carrier map satisfies the actual restricted action equation.
private def identityRestriction : M ⟶ (Mod.comap (𝟙 A)).obj M :=
  Mod.Hom.mk' (𝟙 M.X) (by
    change M.mod.smul ≫ 𝟙 M.X =
      (A ◁ 𝟙 M.X) ≫ ((𝟙 A) ▷ M.X) ≫ M.mod.smul
    simp)

private abbrev quotientRead := fromRestriction (𝟙 A) identityRestriction

private lemma π_quotientRead : π (𝟙 A) M ≫ quotientRead = ε := by
  rw [π_fromRestriction]
  have hε : (freeModHomEquiv A M.X M).symm (𝟙 M.X) = ε :=
    (freeModHomEquiv_symm_apply A M.X M (𝟙 M.X)).trans
      (freeModAdjunction_counit_app A M).symm
  exact hε

private lemma moduleProjection_read_value :
    quotientRead.hom.hom moduleProjectionWord = (2 : R) := by
  have h := congrArg
    (fun f : F.obj M.X ⟶ M => f.hom.hom rawWord) π_quotientRead
  change quotientRead.hom.hom moduleProjectionWord = ε.hom.hom rawWord at h
  exact h.trans counit_value

private lemma moduleProjection_nonzero : moduleProjectionWord ≠ 0 := by
  intro h
  let c : (object (𝟙 A) M).X →ₗ[R] R := quotientRead.hom.hom
  have hc : c moduleProjectionWord = (2 : R) := moduleProjection_read_value
  have hz : c 0 = (0 : R) := c.map_zero
  have hv : (2 : R) = 0 := hc.symm.trans ((congrArg c h).trans hz)
  exact (by decide : (2 : R) ≠ 0) hv

private lemma rawWord_three_smul : (3 : R) • rawWord = 0 := by
  have ht : (3 : R) • ((2 : R) ⊗ₜ[R] (1 : R)) = 0 := by
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    have h : (3 : R) * 2 = 0 := by decide
    rw [h, TensorProduct.zero_tmul]
  change (3 : R) • e.hom ((2 : R) ⊗ₜ[R] (1 : R)) = 0
  have hs := e.hom.map_smul (3 : R) ((2 : R) ⊗ₜ[R] (1 : R))
  have hz := (congrArg e.hom ht).trans e.hom.map_zero
  exact hs.symm.trans hz

example : (carrierIso (𝟙 A) M).hom.hom ((π (𝟙 A) M).hom.hom rawWord) =
    (relativeTensorπ (𝟙 A) M).hom ((2 : R) ⊗ₜ[R] (1 : R)) :=
  projection_comparison

example : moduleProjectionWord ≠ 0 := moduleProjection_nonzero

example : relativeWord ≠ 0 := by
  intro h
  have hz : (carrierIso (𝟙 A) M).hom.hom moduleProjectionWord = 0 :=
    projection_comparison.trans h
  have hi := congrArg (carrierIso (𝟙 A) M).inv.hom hz
  have hid := congrArg
    (fun f : (object (𝟙 A) M).X ⟶ (object (𝟙 A) M).X => f.hom moduleProjectionWord)
    (carrierIso (𝟙 A) M).hom_inv_id
  change (carrierIso (𝟙 A) M).inv.hom
    ((carrierIso (𝟙 A) M).hom.hom moduleProjectionWord) = moduleProjectionWord at hid
  exact moduleProjection_nonzero
    (hid.symm.trans (hi.trans (carrierIso (𝟙 A) M).inv.hom.map_zero))

example : (3 : R) • moduleProjectionWord = 0 := by
  change (3 : R) • (π (𝟙 A) M).hom.hom rawWord = 0
  rw [← (π (𝟙 A) M).hom.hom.map_smul, rawWord_three_smul,
    (π (𝟙 A) M).hom.hom.map_zero]

example : (3 : R) • relativeWord = 0 := by
  rw [← projection_comparison, ← (carrierIso (𝟙 A) M).hom.hom.map_smul]
  have h : (3 : R) • moduleProjectionWord = 0 := by
    change (3 : R) • (π (𝟙 A) M).hom.hom rawWord = 0
    rw [← (π (𝟙 A) M).hom.hom.map_smul, rawWord_three_smul,
      (π (𝟙 A) M).hom.hom.map_zero]
  rw [h, (carrierIso (𝟙 A) M).hom.hom.map_zero]

-- The two-stage input is made by two forward generators on the literal coefficient.
private def twoStageWord : (object (𝟙 A) (object (𝟙 A) M)).X :=
  (generator (𝟙 A) (object (𝟙 A) M)).hom
    ((generator (𝟙 A) M).hom (2 : R))

example : (((Mod.extendScalarsComp (𝟙 A) (𝟙 A)).hom.app M).hom).hom twoStageWord =
    (generator (𝟙 A ≫ 𝟙 A) M).hom (2 : R) := by
  have h := extendScalarsComp_generator (𝟙 A) (𝟙 A) M
  have hv := congrArg
    (fun f : M.X ⟶ (object (𝟙 A ≫ 𝟙 A) M).X => f.hom (2 : R)) h
  change (((Mod.extendScalarsComp (𝟙 A) (𝟙 A)).hom.app M).hom).hom twoStageWord =
    (generator (𝟙 A ≫ 𝟙 A) M).hom (2 : R) at hv
  exact hv

private abbrev twoStageRead : (object (𝟙 A) (object (𝟙 A) M)).X ⟶ M.X :=
  ((identityInduction.hom.app (object (𝟙 A) M)).hom) ≫
    ((identityInduction.hom.app M).hom)

private lemma twoStage_read_value : twoStageRead.hom twoStageWord = (2 : R) := by
  have h := extendScalarsId_generator (C := C) (A := A) (object (𝟙 A) M)
  have hv := congrArg
    (fun f : (object (𝟙 A) M).X ⟶ (object (𝟙 A) M).X => f.hom inductionWord) h
  change ((identityInduction.hom.app (object (𝟙 A) M)).hom).hom twoStageWord =
    inductionWord at hv
  change ((identityInduction.hom.app M).hom).hom
    (((identityInduction.hom.app (object (𝟙 A) M)).hom).hom twoStageWord) = (2 : R)
  rw [hv]
  exact induction_value

example : twoStageWord ≠ 0 := by
  intro h
  let c : (object (𝟙 A) (object (𝟙 A) M)).X →ₗ[R] R := twoStageRead.hom
  have hc : c twoStageWord = (2 : R) := twoStage_read_value
  have hz : c 0 = (0 : R) := c.map_zero
  have hv : (2 : R) = 0 := hc.symm.trans ((congrArg c h).trans hz)
  exact (by decide : (2 : R) ≠ 0) hv

example : (3 : R) • twoStageWord = 0 := by
  let c : M.X →ₗ[R] (object (𝟙 A) (object (𝟙 A) M)).X :=
    (generator (𝟙 A) (object (𝟙 A) M)).hom.comp (generator (𝟙 A) M).hom
  let x : M.X := (2 : R)
  change (3 : R) • c x = 0
  have hx : (3 : R) • x = 0 := by
    change (3 : R) * 2 = 0
    decide
  exact (c.map_smul (3 : R) x).symm.trans ((congrArg c hx).trans c.map_zero)

-- A reflexive pair with a nonzero difference is constructed in ModuleCat first.
private abbrev P : C := ModuleCat.of R (R × R)

private def ambientLeft : P ⟶ M.X :=
  ModuleCat.ofHom (LinearMap.fst R R R)

private def ambientRight : P ⟶ M.X :=
  ModuleCat.ofHom (LinearMap.fst R R R + (3 : R) • LinearMap.snd R R R)

private def ambientSection : M.X ⟶ P :=
  ModuleCat.ofHom (LinearMap.inl R R R)

private lemma ambientSection_left : ambientSection ≫ ambientLeft = 𝟙 M.X := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma ambientSection_right : ambientSection ≫ ambientRight = 𝟙 M.X := by
  apply ModuleCat.hom_ext
  change (LinearMap.fst R R R + (3 : R) • LinearMap.snd R R R).comp
    (LinearMap.inl R R R) = LinearMap.id
  apply LinearMap.ext
  intro x
  change x + (3 : R) * 0 = x
  simp only [mul_zero, add_zero]

private instance ambientReflexive : IsReflexivePair ambientLeft ambientRight :=
  IsReflexivePair.mk' ambientSection ambientSection_left ambientSection_right

private lemma ambientLeft_ne_right : ambientLeft ≠ ambientRight := by
  intro h
  have hv := congrArg (fun f : P ⟶ M.X => f.hom ((0 : R), (1 : R))) h
  change (0 : R) = 0 + 3 * 1 at hv
  exact (by decide : (0 : R) ≠ 0 + 3 * 1) hv

private abbrev freeLeft : F.obj P ⟶ F.obj M.X := F.map ambientLeft
private abbrev freeRight : F.obj P ⟶ F.obj M.X := F.map ambientRight

private instance freeReflexive : IsReflexivePair freeLeft freeRight :=
  IsReflexivePair.mk' (F.map ambientSection)
    (by
      change F.map ambientSection ≫ F.map ambientLeft = 𝟙 (F.obj M.X)
      rw [← F.map_comp, ambientSection_left, F.map_id])
    (by
      change F.map ambientSection ≫ F.map ambientRight = 𝟙 (F.obj M.X)
      rw [← F.map_comp, ambientSection_right, F.map_id])

example : ambientLeft ≠ ambientRight := ambientLeft_ne_right

example : freeLeft ≠ freeRight := by
  intro h
  have hf := congrArg Mod.Hom.hom h
  change A ◁ ambientLeft = A ◁ ambientRight at hf
  have hn : (λ_ P).hom ≫ ambientLeft = (λ_ P).hom ≫ ambientRight := by
    rw [← leftUnitor_naturality ambientLeft, ← leftUnitor_naturality ambientRight, hf]
  exact ambientLeft_ne_right ((cancel_epi (λ_ P).hom).1 hn)

example : CreatesColimit (parallelPair freeLeft freeRight) (Mod.forget A) :=
  Mod.forgetCreatesReflexiveCoequalizers A freeLeft freeRight

example : IsColimit ((Mod.forget A).mapCocone
    (Cofork.ofπ (coequalizer.π freeLeft freeRight)
      (coequalizer.condition freeLeft freeRight))) := by
  letI : CreatesColimit (parallelPair freeLeft freeRight) (Mod.forget A) :=
    Mod.forgetCreatesReflexiveCoequalizers A freeLeft freeRight
  letI : HasColimit (parallelPair freeLeft freeRight) :=
    hasColimit_of_created (parallelPair freeLeft freeRight) (Mod.forget A)
  exact isColimitOfPreserves (Mod.forget A) (coequalizerIsCoequalizer freeLeft freeRight)

namespace NonUnit

open MathlibExt.SpectraSource
open CategoryTheory.Mod.ExtensionOfScalars

private abbrev productMon : Mon C :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of R (R × R))

private abbrev coefficientMon : Mon C :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of R R)

private abbrev sourceA : C := productMon.X
private abbrev targetB : C := coefficientMon.X

private instance sourceMonObj : MonObj sourceA := productMon.mon
private instance targetMonObj : MonObj targetB := coefficientMon.mon

private abbrev projectionMon : productMon ⟶ coefficientMon :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.map
    (AlgCat.ofHom (AlgHom.fst R R R))

private abbrev projection : sourceA ⟶ targetB := projectionMon.hom
private instance projectionIsMonHom : IsMonHom projection := projectionMon.isMonHom_hom

private abbrev sourceRegular : Mod C sourceA := Mod.regular sourceA
private abbrev targetRegular : Mod C targetB := Mod.regular targetB

private instance targetModuleCoequalizers : HasCoequalizers (Mod C targetB) := by
  letI : PreservesColimitsOfSize.{0, 0} (tensorLeft targetB) :=
    (CategoryTheory.ihom.adjunction targetB).leftAdjoint_preservesColimits
  letI : HasColimitsOfSize.{0, 0} (Mod C targetB) := Mod.hasColimits targetB
  infer_instance

private def firstIdempotent : sourceRegular.X := ((1, 0) : R × R)
private def secondIdempotent : sourceRegular.X := ((0, 1) : R × R)

private def firstClass : (object projection sourceRegular).X :=
  (generator projection sourceRegular).hom firstIdempotent

private def secondClass : (object projection sourceRegular).X :=
  (generator projection sourceRegular).hom secondIdempotent

private lemma projection_first : projection.hom firstIdempotent = (1 : R) := rfl
private lemma projection_second : projection.hom secondIdempotent = (0 : R) := rfl

private lemma projection_linear :
    sourceRegular.mod.smul ≫ projection =
      (sourceA ◁ projection) ≫ (projection ▷ targetRegular.X) ≫
        targetRegular.mod.smul := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a m
  change a.1 * m.1 = a.1 * m.1
  rfl

private def firstRestrictionReader :
    sourceRegular ⟶ (Mod.comap projection).obj targetRegular :=
  Mod.Hom.mk' projection projection_linear

private abbrev firstReader : object projection sourceRegular ⟶ targetRegular :=
  fromRestriction projection firstRestrictionReader

private lemma firstReader_generator :
    generator projection sourceRegular ≫ firstReader.hom = projection := by
  have h := congrArg Mod.Hom.hom
    ((homEquiv projection sourceRegular targetRegular).apply_symm_apply firstRestrictionReader)
  change (toRestriction projection firstReader).hom = projection at h
  rw [toRestriction_hom] at h
  exact h

private lemma firstClass_read : firstReader.hom.hom firstClass = (1 : R) := by
  have h := congrArg (fun f : sourceRegular.X ⟶ targetRegular.X => f.hom firstIdempotent)
    firstReader_generator
  change firstReader.hom.hom firstClass = projection.hom firstIdempotent at h
  exact h.trans projection_first

private def balancingWitness :
    ((freeMod targetB).obj (sourceA ⊗ sourceRegular.X)).X :=
  (1 : R) ⊗ₜ[R] (((0, 1) : R × R) ⊗ₜ[R] ((1, 1) : R × R))

private lemma balancing_left :
    (leftMap (B := targetB) sourceRegular).hom.hom balancingWitness =
      (freeModι targetB sourceRegular.X).hom secondIdempotent := by
  change (1 : R) ⊗ₜ[R] (((0, 1) : R × R) * ((1, 1) : R × R)) =
    (freeModι targetB sourceRegular.X).hom secondIdempotent
  rw [freeModι_def]
  change (1 : R) ⊗ₜ[R] (((0, 1) : R × R) * ((1, 1) : R × R)) =
    (1 : R) ⊗ₜ[R] ((0, 1) : R × R)
  congr 1

private lemma balancing_right :
    (rightMap projection sourceRegular).hom.hom balancingWitness = 0 := by
  rw [rightMap_hom]
  change ((1 : R) * (0 : R)) ⊗ₜ[R] ((1, 1) : R × R) = 0
  rw [mul_zero, TensorProduct.zero_tmul]

private lemma secondClass_zero : secondClass = 0 := by
  have h := congrArg
    (fun f : (freeMod targetB).obj (sourceA ⊗ sourceRegular.X) ⟶
      object projection sourceRegular => f.hom.hom balancingWitness)
    (balance projection sourceRegular)
  change (π projection sourceRegular).hom.hom
      ((leftMap (B := targetB) sourceRegular).hom.hom balancingWitness) =
    (π projection sourceRegular).hom.hom
      ((rightMap projection sourceRegular).hom.hom balancingWitness) at h
  rw [balancing_left, balancing_right, (π projection sourceRegular).hom.hom.map_zero] at h
  change secondClass = 0 at h
  exact h

example : secondIdempotent ≠ 0 := by
  change ((0, 1) : R × R) ≠ 0
  decide

example : secondClass = 0 := secondClass_zero

example : firstReader.hom.hom firstClass = (1 : R) := firstClass_read

example : firstClass ≠ 0 := by
  intro h
  have he : (1 : R) = 0 := firstClass_read.symm.trans
    ((congrArg firstReader.hom.hom h).trans firstReader.hom.hom.map_zero)
  exact (by decide : (1 : R) ≠ 0) he

example : firstClass ≠ secondClass := by
  rw [secondClass_zero]
  intro h
  have he : (1 : R) = 0 := firstClass_read.symm.trans
    ((congrArg firstReader.hom.hom h).trans firstReader.hom.hom.map_zero)
  exact (by decide : (1 : R) ≠ 0) he

private instance productIsCommMonObj : IsCommMonObj sourceA where
  mul_comm := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    change R × R at a b
    change b * a = a * b
    exact _root_.mul_comm b a

private abbrev productCommMon : CommMon C := ⟨sourceA⟩
private abbrev homRegular : Mod C productCommMon.X := Mod.regular productCommMon.X
private abbrev nativeHom := (CategoryTheory.Mod.ihom homRegular).obj homRegular

private def identityHomGenerator : 𝟙_ C ⟶ nativeHom :=
  CategoryTheory.Mod.ihomHomEquiv homRegular (𝟙_ C) homRegular
    (CategoryTheory.Mod.tensorLeftUnitIso homRegular).hom

private def nativeIdentity : nativeHom := identityHomGenerator.hom (1 : R)

private lemma identity_inclusion :
    identityHomGenerator ≫ CategoryTheory.Mod.ihomι homRegular homRegular =
      MonoidalClosed.curry (ρ_ homRegular.X).hom := by
  change CategoryTheory.Mod.ihomHomEquiv homRegular (𝟙_ C) homRegular
      (CategoryTheory.Mod.tensorLeftUnitIso homRegular).hom ≫
    CategoryTheory.Mod.ihomι homRegular homRegular = _
  rw [CategoryTheory.Mod.ihomHomEquiv_apply_comp_ihomι,
    CategoryTheory.Mod.tensorLeftUnitIso_hom_hom]

private lemma identity_value (x : R × R) :
    ((CategoryTheory.Mod.ihomι homRegular homRegular).hom nativeIdentity).hom x = x := by
  have h := congrArg
    (fun f : 𝟙_ C ⟶ (homRegular.X ⟶[C] homRegular.X) => (f.hom (1 : R)).hom x)
    identity_inclusion
  change ((CategoryTheory.Mod.ihomι homRegular homRegular).hom nativeIdentity).hom x =
    ((MonoidalClosed.curry (ρ_ homRegular.X).hom).hom (1 : R)).hom x at h
  have hc : ((MonoidalClosed.curry (ρ_ homRegular.X).hom).hom (1 : R)).hom x =
      (ρ_ homRegular.X).hom (x ⊗ₜ[R] (1 : R)) :=
    ModuleCat.monoidalClosed_curry (ρ_ homRegular.X).hom x (1 : R)
  have hρ : (ρ_ homRegular.X).hom (x ⊗ₜ[R] (1 : R)) = x := by
    change (TensorProduct.rid R (R × R)) (x ⊗ₜ[R] (1 : R)) = x
    simp
  exact h.trans (hc.trans hρ)

private def coordinateSwap : homRegular.X ⟶ homRegular.X :=
  ModuleCat.ofHom (LinearEquiv.prodComm R R R).toLinearMap

private lemma coordinateSwap_not_product_linear :
    ¬ CategoryTheory.IsModHom sourceA coordinateSwap := by
  intro h
  have hs := h.smul_hom
  have hv := congrArg
    (fun f : sourceA ⊗ homRegular.X ⟶ homRegular.X =>
      f.hom (((1, 0) : R × R) ⊗ₜ[R] ((1, 0) : R × R))) hs
  change ((0, 1) : R × R) = ((0, 0) : R × R) at hv
  exact (by decide : ((0, 1) : R × R) ≠ (0, 0)) hv

private abbrev targetHom :=
  (CategoryTheory.Mod.internalHomToTarget productCommMon homRegular).obj homRegular

private def firstActedIdentity : targetHom.X :=
  targetHom.mod.smul.hom (((1, 0) : R × R) ⊗ₜ[R] nativeIdentity)

private lemma target_action_value (a x : R × R) :
    ((CategoryTheory.Mod.ihomι homRegular homRegular).hom
      (targetHom.mod.smul.hom (a ⊗ₜ[R] nativeIdentity))).hom x = a * x := by
  have h := CategoryTheory.Mod.internalHomToTarget_smul_comp_ihomι
    productCommMon homRegular homRegular
  have hv := congrArg
    (fun f : sourceA ⊗ nativeHom ⟶ (homRegular.X ⟶[C] homRegular.X) =>
      (f.hom (a ⊗ₜ[R] nativeIdentity)).hom x) h
  let read : nativeHom → R × R := fun t =>
    ((CategoryTheory.Mod.ihomι homRegular homRegular).hom t).hom x
  change ((CategoryTheory.Mod.ihomι homRegular homRegular).hom
      (targetHom.mod.smul.hom (a ⊗ₜ[R] nativeIdentity))).hom x =
    a * read nativeIdentity at hv
  have hi : read nativeIdentity = x := identity_value x
  exact hv.trans (congrArg (fun y : R × R => a * y) hi)

example : ((CategoryTheory.Mod.ihomι homRegular homRegular).hom nativeIdentity).hom
    ((1, 0) : R × R) = (1, 0) := identity_value _

example : ¬ CategoryTheory.IsModHom sourceA coordinateSwap :=
  coordinateSwap_not_product_linear

example : ((CategoryTheory.Mod.ihomι homRegular homRegular).hom firstActedIdentity).hom
    ((1, 0) : R × R) = (1, 0) := by
  exact (target_action_value (1, 0) (1, 0)).trans
      (show ((1, 0) : R × R) * ((1, 0) : R × R) = ((1, 0) : R × R) from by decide)

example : ((CategoryTheory.Mod.ihomι homRegular homRegular).hom firstActedIdentity).hom
    ((0, 1) : R × R) = 0 := by
  exact (target_action_value (1, 0) (0, 1)).trans
      (show ((1, 0) : R × R) * ((0, 1) : R × R) = (0 : R × R) from by decide)

example : firstActedIdentity ≠ 0 := by
  intro h
  let read : nativeHom → R × R := fun t =>
    ((CategoryTheory.Mod.ihomι homRegular homRegular).hom t).hom (1, 0)
  have hread : read firstActedIdentity = ((1, 0) : R × R) :=
    (target_action_value (1, 0) (1, 0)).trans
      (show ((1, 0) : R × R) * ((1, 0) : R × R) = ((1, 0) : R × R) from by decide)
  have hz : read 0 = 0 := by
    have hzero := (CategoryTheory.Mod.ihomι homRegular homRegular).hom.map_zero
    exact congrArg (fun g : homRegular.X ⟶[C] homRegular.X =>
      g.hom ((1, 0) : R × R)) hzero
  have he : ((1, 0) : R × R) = 0 := hread.symm.trans ((congrArg read h).trans hz)
  exact (by decide : ((1, 0) : R × R) ≠ 0) he

example : firstActedIdentity ≠ nativeIdentity := by
  intro h
  have hv := congrArg
    (fun t : nativeHom => ((CategoryTheory.Mod.ihomι homRegular homRegular).hom t).hom
      ((0, 1) : R × R)) h
  change ((CategoryTheory.Mod.ihomι homRegular homRegular).hom firstActedIdentity).hom
      ((0, 1) : R × R) =
    ((CategoryTheory.Mod.ihomι homRegular homRegular).hom nativeIdentity).hom
      ((0, 1) : R × R) at hv
  have hi : ((CategoryTheory.Mod.ihomι homRegular homRegular).hom nativeIdentity).hom
      ((0, 1) : R × R) = ((0, 1) : R × R) := identity_value _
  have hz : ((CategoryTheory.Mod.ihomι homRegular homRegular).hom firstActedIdentity).hom
      ((0, 1) : R × R) = 0 :=
    (target_action_value (1, 0) (0, 1)).trans
      (show ((1, 0) : R × R) * ((0, 1) : R × R) = (0 : R × R) from by decide)
  exact (by decide : (0 : R × R) ≠ (0, 1)) (hz.symm.trans (hv.trans hi))

end NonUnit

end FreeInductionTorsionTests
