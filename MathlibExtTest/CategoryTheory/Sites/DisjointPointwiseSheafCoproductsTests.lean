/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.IsConnected
import MathlibExt.CategoryTheory.Sites.DisjointPointwiseSheafCoproducts

/-! # Tests for disjoint pointwise sheaf coproducts -/

namespace CategoryTheory.DisjointPointwiseSheafCoproductsTests

open Limits Opposite

private abbrev trivialNat : GrothendieckTopology ℕ := ⊥

private instance : trivialNat.IsLocallyConnectedSite where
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
  obj X := Fin (2 - X.unop)
  map f := TypeCat.ofHom (Fin.castLE (Nat.sub_le_sub_left (leOfHom f.unop) 2))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private abbrev summands (_ : Bool) : Sheaf trivialNat (Type 0) :=
  ⟨shrinking, Presheaf.isSheaf_bot shrinking⟩

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
private def zeroAtOne : Fin (2 - (1 : ℕ)) := 0
private def zeroAtZero : Fin (2 - (0 : ℕ)) := 0

-- In the native self-pullback, the summand's section is read unchanged by both projections.
example : let h := Sheaf.isPullback_pointwiseSumι_self summands false
    let p := h.isoPullback.hom.hom.app (op 1) zeroAtOne
    (pullback.fst (Sheaf.pointwiseSumι summands false) (Sheaf.pointwiseSumι summands false)).hom.app
        (op 1) p = zeroAtOne ∧
      (pullback.snd (Sheaf.pointwiseSumι summands false) (Sheaf.pointwiseSumι summands false)).hom.app
        (op 1) p = zeroAtOne := by
  dsimp only
  let h := Sheaf.isPullback_pointwiseSumι_self summands false
  exact ⟨congrArg (fun g : summands false ⟶ summands false ↦ g.hom.app (op 1) zeroAtOne)
      h.isoPullback_hom_fst,
    congrArg (fun g : summands false ⟶ summands false ↦ g.hom.app (op 1) zeroAtOne)
      h.isoPullback_hom_snd⟩

-- The native distinct-tag pullback is initial and its section over zero cannot exist.
example : Nonempty (IsInitial (pullback (Sheaf.pointwiseSumι summands false)
    (Sheaf.pointwiseSumι summands true))) :=
  ⟨Sheaf.pointwiseEmptyIsInitial.ofIso
    (Sheaf.isPullback_pointwiseSumι_of_ne summands Bool.false_ne_true).isoPullback⟩

example : IsEmpty ((pullback (Sheaf.pointwiseSumι summands false)
    (Sheaf.pointwiseSumι summands true)).obj.obj (op 0)) := by
  refine ⟨fun p ↦ ?_⟩
  let e := (Sheaf.isPullback_pointwiseSumι_of_ne summands Bool.false_ne_true).isoPullback
  exact ((e.inv.hom.app (op 0) p).1 : PEmpty).elim

-- Tag each section by whether its underlying label is one. This is not a constant tag map.
private def tagSections : summands false ⟶ Sheaf.pointwiseSum summands :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun x : Fin (2 - U.unop) ↦
        (⟨decide (x.val = 1), x⟩ : (Sheaf.pointwiseSum summands).obj.obj U))
     naturality := by intro U V f; ext x; rfl }⟩

private noncomputable def selected :
    (pullback tagSections (Sheaf.pointwiseSumι summands false)).obj.obj (op 1) :=
  (Sheaf.pullbackPointwiseSumιSectionsEquiv tagSections false (op 1)).symm ⟨zeroAtOne, rfl⟩

-- A literal lift is restricted along the nonidentity arrow in the actual pullback. Both
-- coordinates are then read using the genuine projections, including the retained tag.
example :
    let p := (pullback tagSections (Sheaf.pointwiseSumι summands false)).obj.map step.op selected
    (pullback.fst tagSections (Sheaf.pointwiseSumι summands false)).hom.app (op 0) p = zeroAtZero ∧
      (pullback.snd tagSections (Sheaf.pointwiseSumι summands false)).hom.app (op 0) p = zeroAtZero := by
  dsimp only
  let p := (pullback tagSections (Sheaf.pointwiseSumι summands false)).obj.map step.op selected
  have hsource : (pullback.fst tagSections (Sheaf.pointwiseSumι summands false)).hom.app
      (op 1) selected = zeroAtOne :=
    congrArg Subtype.val
      ((Sheaf.pullbackPointwiseSumιSectionsEquiv tagSections false (op 1)).apply_symm_apply
        ⟨zeroAtOne, rfl⟩)
  have hfst : (pullback.fst tagSections (Sheaf.pointwiseSumι summands false)).hom.app
      (op 0) p = zeroAtZero :=
    (ConcreteCategory.congr_hom
      ((pullback.fst tagSections (Sheaf.pointwiseSumι summands false)).hom.naturality step.op)
      selected).trans (congrArg ((summands false).obj.map step.op) hsource)
  have hsnd := Sheaf.pullback_pointwiseSumι_tagged tagSections false (op 0) p
  rw [hfst] at hsnd
  exact ⟨hfst, (eq_of_heq (Sigma.mk.inj hsnd).2).symm⟩

-- The other tag cannot be selected over one, where every source section has value zero.
example : IsEmpty ((pullback tagSections (Sheaf.pointwiseSumι summands true)).obj.obj (op 1)) := by
  refine ⟨fun p ↦ ?_⟩
  let x := Sheaf.pullbackPointwiseSumιSectionsEquiv tagSections true (op 1) p
  have h := x.property
  change decide ((x.val : Fin 1).val = 1) = true at h
  simp at h

-- Use a different target sheaf and change the payload, not only the tag.
private abbrev payloads (_ : Bool) : Sheaf trivialNat (Type 0) :=
  ⟨(Functor.const ℕᵒᵖ).obj ℕ, isSheaf_const_obj trivialNat ℕ⟩

private def shiftedTags : summands false ⟶ Sheaf.pointwiseSum payloads :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun x : Fin (2 - U.unop) ↦
        (⟨decide (x.val = 1), x.val + 7⟩ : (Sheaf.pointwiseSum payloads).obj.obj U))
     naturality := by intro U V f; ext x; rfl }⟩

private noncomputable def shiftedLift :
    (pullback shiftedTags (Sheaf.pointwiseSumι payloads false)).obj.obj (op 1) :=
  (Sheaf.pullbackPointwiseSumιSectionsEquiv shiftedTags false (op 1)).symm ⟨zeroAtOne, rfl⟩

-- Restrict the literal lift and evaluate each native projection using its naturality. The
-- first reads the original zero-valued section, while the second reads the shifted payload.
example :
    let p := (pullback shiftedTags (Sheaf.pointwiseSumι payloads false)).obj.map step.op shiftedLift
    (pullback.fst shiftedTags (Sheaf.pointwiseSumι payloads false)).hom.app (op 0) p = zeroAtZero ∧
      (pullback.snd shiftedTags (Sheaf.pointwiseSumι payloads false)).hom.app (op 0) p = (7 : ℕ) := by
  dsimp only
  have hsource : (pullback.fst shiftedTags (Sheaf.pointwiseSumι payloads false)).hom.app
      (op 1) shiftedLift = zeroAtOne :=
    congrArg Subtype.val
      ((Sheaf.pullbackPointwiseSumιSectionsEquiv shiftedTags false (op 1)).apply_symm_apply
        ⟨zeroAtOne, rfl⟩)
  have htarget : (pullback.snd shiftedTags (Sheaf.pointwiseSumι payloads false)).hom.app
      (op 1) shiftedLift = (7 : ℕ) := by
    have tagged := Sheaf.pullback_pointwiseSumι_tagged shiftedTags false (op 1) shiftedLift
    rw [hsource] at tagged
    exact (eq_of_heq (Sigma.mk.inj tagged).2).symm
  constructor
  · exact (ConcreteCategory.congr_hom
      ((pullback.fst shiftedTags (Sheaf.pointwiseSumι payloads false)).hom.naturality step.op)
      shiftedLift).trans (congrArg ((summands false).obj.map step.op) hsource)
  · exact (ConcreteCategory.congr_hom
      ((pullback.snd shiftedTags (Sheaf.pointwiseSumι payloads false)).hom.naturality step.op)
      shiftedLift).trans htarget

end CategoryTheory.DisjointPointwiseSheafCoproductsTests
