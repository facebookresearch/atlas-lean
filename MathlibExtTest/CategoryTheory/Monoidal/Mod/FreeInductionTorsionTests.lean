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
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
meta import Mathlib.Tactic.NormNum

/-!
# Free-module and induction coordinates with torsion coefficients

The ground ring is ℤ/6. Two is a nonzero coefficient, and multiplication
by three kills it. Raw pure tensors and induction generators are formed
before the counit and identity-induction comparison. Concrete internal-Hom
equalizers and their maps are constructed on the regular unit module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace FreeInductionTorsionTests

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev A : C := 𝟙_ C
private abbrev M : Mod C A := Mod.regular A

private instance unitModuleTwo : OfNat M.X 2 := by
  change OfNat R 2
  infer_instance
private abbrev F := Mod.free A
private abbrev e : A ⊗ M.X ⟶ (F.obj M.X).X :=
  eqToHom (Mod.free_obj A M.X).symm

private def rawWord : (F.obj M.X).X :=
  e.hom ((2 : R) ⊗ₜ[R] (1 : R))

private abbrev ε := (Mod.freeForgetAdjunction A).counit.app M

private lemma counit_value : ε.hom.hom rawWord = (2 : R) := by
  have h := Mod.freeForgetAdjunction_counit_app_hom A M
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

private abbrev identityInduction := inductionIdIso (A := A)

private lemma induction_value :
    ((identityInduction.hom.app M).hom).hom inductionWord = (2 : R) := by
  have h := inductionIdIso_generator (C := C) (A := A) M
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

example : generator (𝟙 A) M ≫ ((induction (𝟙 A)).map twice).hom =
    twice.hom ≫ generator (𝟙 A) M := generator_naturality (𝟙 A) twice

example : ((adjunction (𝟙 A)).unit.app M).hom = generator (𝟙 A) M :=
  unit_hom (𝟙 A) M

example : π (𝟙 A) ((Mod.comap (𝟙 A)).obj M) ≫
    (adjunction (𝟙 A)).counit.app M = ε := π_counit (𝟙 A) M

private abbrev commA : CommMon C := CommMon.trivial C

private instance moduleEqualizers : HasEqualizers (Mod C commA.X) := by
  letI : HasLimitsOfSize.{0, 0} (Mod C commA.X) := Mod.hasLimits commA.X
  infer_instance

private abbrev H := (Mod.internalHomToTarget commA M).obj M

example : Mod.internalHomToTargetι commA M M ≫ Mod.internalHomPre commA M M =
    Mod.internalHomToTargetι commA M M ≫ Mod.internalHomPost commA M M :=
  Mod.internalHomToTarget_condition commA M M

example : IsLimit (Fork.ofι (Mod.internalHomToTargetι commA M M)
    (Mod.internalHomToTarget_condition commA M M)) := Mod.internalHomToTargetIsLimit commA M M

example : ((Mod.internalHomToTarget commA M).map twice).hom ≫ Mod.internalHomToTargetι commA M M =
    Mod.internalHomToTargetι commA M M ≫ (ihom M.X).map twice.hom :=
  Mod.internalHomToTargetMap commA M twice


-- The tensor adjunction supplies preservation in the native coefficient category.
private instance tensorPreservesColimits :
    PreservesColimitsOfSize.{0, 0} (tensorLeft A) :=
  (ihom.adjunction A).leftAdjoint_preservesColimits

private instance tensorPreservesReflexiveCoequalizers :
    CategoryTheory.Monad.PreservesColimitOfIsReflexivePair (tensorLeft A) where
  out := fun {X Y} f g _ => inferInstance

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
  change ((Mod.freeForgetAdjunction A).homEquiv M.X M).symm (𝟙 M.X) = ε
  exact (Mod.freeForgetAdjunction A).homEquiv_symm_id M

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

example : (((inductionCompIso (𝟙 A) (𝟙 A)).hom.app M).hom).hom twoStageWord =
    (generator (𝟙 A ≫ 𝟙 A) M).hom (2 : R) := by
  have h := inductionCompIso_generator (𝟙 A) (𝟙 A) M
  have hv := congrArg
    (fun f : M.X ⟶ (object (𝟙 A ≫ 𝟙 A) M).X => f.hom (2 : R)) h
  change (((inductionCompIso (𝟙 A) (𝟙 A)).hom.app M).hom).hom twoStageWord =
    (generator (𝟙 A ≫ 𝟙 A) M).hom (2 : R) at hv
  exact hv

private abbrev twoStageRead : (object (𝟙 A) (object (𝟙 A) M)).X ⟶ M.X :=
  ((identityInduction.hom.app (object (𝟙 A) M)).hom) ≫
    ((identityInduction.hom.app M).hom)

private lemma twoStage_read_value : twoStageRead.hom twoStageWord = (2 : R) := by
  have h := inductionIdIso_generator (C := C) (A := A) (object (𝟙 A) M)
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

end FreeInductionTorsionTests
