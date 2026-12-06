/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.IsConnected
import MathlibExt.CategoryTheory.Sites.PointwiseSheafCoproductPullbackStability

/-! # Tests for the coproduct of chosen summand pullbacks -/

namespace CategoryTheory.PointwiseSheafCoproductPullbackStabilityTests

open Limits Opposite

private abbrev topology : GrothendieckTopology ℕ := ⊥

private instance : topology.IsLocallyConnectedSite where
  isConnected_of_mem := by
    intro X S hS
    have htop := GrothendieckTopology.bot_covering.mp hS
    subst S
    let anchor := (⊤ : Sieve X).arrows.categoryMk (𝟙 X) trivial
    apply isConnected_of_isTerminal (x := anchor)
    refine IsTerminal.ofUniqueHom (fun arrow ↦ ⟨Over.homMk arrow.obj.hom (Category.comp_id _)⟩) ?_
    intro arrow f
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext (Subsingleton.elim _ _)

private abbrev shrinking : ℕᵒᵖ ⥤ Type where
  obj U := Fin (2 - U.unop)
  map f := TypeCat.ofHom (Fin.castLE (Nat.sub_le_sub_left (leOfHom f.unop) 2))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private abbrev source : Sheaf topology (Type 0) := ⟨shrinking, Presheaf.isSheaf_bot shrinking⟩

private abbrev targets (_ : Bool) : Sheaf topology (Type 0) :=
  ⟨(Functor.const ℕᵒᵖ).obj ℕ, isSheaf_const_obj topology ℕ⟩

private def tagAndShift : source ⟶ Sheaf.pointwiseSum targets :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun x : Fin (2 - U.unop) ↦
        (⟨decide (x.val = 1), x.val + 7⟩ : (Sheaf.pointwiseSum targets).obj.obj U))
     naturality := by intro U V f; ext x; rfl }⟩

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
private def zeroAtOne : source.obj.obj (op 1) := (0 : Fin 1)
private def zeroAtZero : source.obj.obj (op 0) := (0 : Fin 2)
private def oneAtZero : source.obj.obj (op 0) := (1 : Fin 2)

private noncomputable abbrev selected (i : Bool) :=
  pullback tagAndShift (Sheaf.pointwiseSumι targets i)
private noncomputable abbrev first (i : Bool) : selected i ⟶ source :=
  pullback.fst tagAndShift (Sheaf.pointwiseSumι targets i)
private noncomputable abbrev second (i : Bool) : selected i ⟶ targets i :=
  pullback.snd tagAndShift (Sheaf.pointwiseSumι targets i)

private noncomputable def liftFalse : (selected false).obj.obj (op 1) :=
  (Sheaf.pullbackPointwiseSumιSectionsEquiv tagAndShift false (op 1)).symm ⟨zeroAtOne, rfl⟩

private noncomputable def liftTrue : (selected true).obj.obj (op 0) :=
  (Sheaf.pullbackPointwiseSumιSectionsEquiv tagAndShift true (op 0)).symm ⟨oneAtZero, rfl⟩

private theorem firstFalse : (first false).hom.app (op 1) liftFalse = zeroAtOne :=
  congrArg Subtype.val
    ((Sheaf.pullbackPointwiseSumιSectionsEquiv tagAndShift false (op 1)).apply_symm_apply
      ⟨zeroAtOne, rfl⟩)

private theorem firstTrue : (first true).hom.app (op 0) liftTrue = oneAtZero :=
  congrArg Subtype.val
    ((Sheaf.pullbackPointwiseSumιSectionsEquiv tagAndShift true (op 0)).apply_symm_apply
      ⟨oneAtZero, rfl⟩)

private noncomputable def restrictedFalse : (selected false).obj.obj (op 0) :=
  (selected false).obj.map step.op liftFalse

private theorem firstRestricted : (first false).hom.app (op 0) restrictedFalse = zeroAtZero :=
  (ConcreteCategory.congr_hom ((first false).hom.naturality step.op) liftFalse).trans
    (congrArg (source.obj.map step.op) firstFalse)

private noncomputable abbrev comparison := Sheaf.pointwiseSumPullbackIso tagAndShift

-- The comparison recovers the two source sections, including the restricted lift.
example : comparison.hom.hom.app (op 0) ⟨false, restrictedFalse⟩ = zeroAtZero :=
  (congrArg (fun g : selected false ⟶ source ↦ g.hom.app (op 0) restrictedFalse)
    (Sheaf.pointwiseSumι_pointwiseSumPullbackIso_hom tagAndShift false)).trans firstRestricted

example : comparison.hom.hom.app (op 0) ⟨true, liftTrue⟩ = oneAtZero :=
  (congrArg (fun g : selected true ⟶ source ↦ g.hom.app (op 0) liftTrue)
    (Sheaf.pointwiseSumι_pointwiseSumPullbackIso_hom tagAndShift true)).trans firstTrue

-- The inverse reads the independently supplied source sections in their literal summands.
example : comparison.inv.hom.app (op 0) zeroAtZero = ⟨false, restrictedFalse⟩ :=
  (congrArg (comparison.inv.hom.app (op 0)) firstRestricted.symm).trans
    (congrArg (fun g : selected false ⟶ Sheaf.pointwiseSum selected ↦
      g.hom.app (op 0) restrictedFalse) (Sheaf.pullbackFst_pointwiseSumPullbackIso_inv
        tagAndShift false))

example : comparison.inv.hom.app (op 0) oneAtZero = ⟨true, liftTrue⟩ :=
  (congrArg (comparison.inv.hom.app (op 0)) firstTrue.symm).trans
    (congrArg (fun g : selected true ⟶ Sheaf.pointwiseSum selected ↦ g.hom.app (op 0) liftTrue)
      (Sheaf.pullbackFst_pointwiseSumPullbackIso_inv tagAndShift true))

private noncomputable def descendPayload : source ⟶ targets false :=
  (Sheaf.pointwiseSumPullbackCofanIsColimit tagAndShift).desc (Cofan.mk (targets false) second)

-- The actual cofan descender along the second projections reads the target payloads, not
-- the original source values zero and one.
example : descendPayload.hom.app (op 0) zeroAtZero = (7 : ℕ) := by
  have tagged := Sheaf.pullback_pointwiseSumι_tagged tagAndShift false (op 0) restrictedFalse
  rw [firstRestricted] at tagged
  have payload : (second false).hom.app (op 0) restrictedFalse = (7 : ℕ) :=
    (eq_of_heq (Sigma.mk.inj tagged).2).symm
  have fac := (Sheaf.pointwiseSumPullbackCofanIsColimit tagAndShift).fac
    (Cofan.mk (targets false) second) (Discrete.mk false)
  exact (congrArg (descendPayload.hom.app (op 0)) firstRestricted.symm).trans
    ((congrArg (fun f : selected false ⟶ targets false ↦ (f.hom.app (op 0) restrictedFalse : ℕ))
      fac).trans payload)

example : descendPayload.hom.app (op 0) oneAtZero = (8 : ℕ) := by
  have tagged := Sheaf.pullback_pointwiseSumι_tagged tagAndShift true (op 0) liftTrue
  rw [firstTrue] at tagged
  have payload : (second true).hom.app (op 0) liftTrue = (8 : ℕ) :=
    (eq_of_heq (Sigma.mk.inj tagged).2).symm
  have fac := (Sheaf.pointwiseSumPullbackCofanIsColimit tagAndShift).fac
    (Cofan.mk (targets false) second) (Discrete.mk true)
  exact (congrArg (descendPayload.hom.app (op 0)) firstTrue.symm).trans
    ((congrArg (fun f : selected true ⟶ targets false ↦ (f.hom.app (op 0) liftTrue : ℕ))
      fac).trans payload)

end CategoryTheory.PointwiseSheafCoproductPullbackStabilityTests
