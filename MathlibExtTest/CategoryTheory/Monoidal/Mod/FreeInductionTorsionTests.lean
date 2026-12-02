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

private abbrev H := (Mod.internalHom commA M).obj M

example : Mod.internalHomι commA M M ≫ Mod.internalHomPre commA M M =
    Mod.internalHomι commA M M ≫ Mod.internalHomPost commA M M :=
  Mod.internalHom_condition commA M M

example : IsLimit (Fork.ofι (Mod.internalHomι commA M M)
    (Mod.internalHom_condition commA M M)) := Mod.internalHomIsLimit commA M M

example : ((Mod.internalHom commA M).map twice).hom ≫ Mod.internalHomι commA M M =
    Mod.internalHomι commA M M ≫ (ihom M.X).map twice.hom :=
  Mod.internalHomMap commA M twice

end FreeInductionTorsionTests
