/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Sites.LeftExact
import MathlibExt.CategoryTheory.Sites.ConnectedComponentsSheafification

/-! # Tests for the components comparison after sheafification -/

namespace CategoryTheory.ConnectedComponentsSheafificationTests

open Limits Opposite

private def zeroArrow (X : ℕ) : (0 : ℕ) ⟶ X := homOfLE (Nat.zero_le X)

private def atomicNat : GrothendieckTopology ℕ :=
  GrothendieckTopology.atomic fun left right ↦
    ⟨0, zeroArrow _, zeroArrow _, Subsingleton.elim (zeroArrow _ ≫ left) (zeroArrow _ ≫ right)⟩

private instance : atomicNat.IsLocallyConnectedSite where
  isConnected_of_mem := by
    intro X S hcover
    obtain ⟨Y, f, hf⟩ := hcover
    have hz : S (zeroArrow X) := by
      have hcomp : zeroArrow Y ≫ f = zeroArrow X := Subsingleton.elim _ _
      rw [← hcomp]
      exact S.downward_closed hf (zeroArrow Y)
    let anchor := S.arrows.categoryMk (zeroArrow X) hz
    apply isConnected_of_isInitial (x := anchor)
    refine IsInitial.ofUniqueHom (fun arrow ↦ ⟨Over.homMk (zeroArrow arrow.obj.left)
      (Subsingleton.elim _ _)⟩) ?_
    intro arrow f
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- Over `m`, sections are the natural numbers at least `m`. Restrictions are inclusions. -/
private def upperSections : ℕᵒᵖ ⥤ Type where
  obj X := { n : ℕ // X.unop ≤ n }
  map f := TypeCat.ofHom (fun n ↦ ⟨n.val, (leOfHom f.unop).trans n.property⟩)
  map_id _ := by ext n; rfl
  map_comp _ _ := by ext n; rfl

private def zeroSieve : Sieve (1 : ℕ) where
  arrows Y _ := Y ≤ 0
  downward_closed hf g := (leOfHom g).trans hf

-- This presheaf is not a sheaf: zero is a matching section on the proper covering sieve
-- of arrows from zero, but does not extend to a section over one.
example : ¬ Presheaf.IsSheaf atomicNat upperSections := by
  intro h
  let values : zeroSieve.arrows.FamilyOfElements upperSections := fun _ _ hf ↦ ⟨0, hf⟩
  have matching : values.Compatible := by
    intro _ _ _ _ _ _ _ _ _ _
    exact Subtype.ext rfl
  have covering : zeroSieve ∈ atomicNat 1 := ⟨0, zeroArrow 1, le_rfl⟩
  obtain ⟨n, hn, _⟩ := (isSheaf_iff_isSheaf_of_type _ _).mp h zeroSieve covering values matching
  have hvalue : n.val = 0 :=
    congrArg (fun x : upperSections.obj (op 0) ↦ x.val) (hn (zeroArrow 1) le_rfl)
  exact (Nat.ne_of_gt (show 0 < n.val from n.property)) hvalue

private def oneAtOne : upperSections.obj (op 1) := ⟨1, le_rfl⟩
private def oneAtZero : upperSections.obj (op 0) := ⟨1, Nat.zero_le _⟩
private def zeroAtZero : upperSections.obj (op 0) := ⟨0, le_rfl⟩

private def labels : upperSections ⟶ (Functor.const ℕᵒᵖ).obj ℕ where
  app X := TypeCat.ofHom (fun n : upperSections.obj X ↦ n.val)
  naturality := by
    intro X Y f
    ext n
    rfl

private noncomputable def readLabel : colimit upperSections ⟶ ℕ :=
  colimit.desc upperSections ⟨ℕ, labels⟩

-- The comparison sends the class of one over one to the class of its restriction after
-- sheafifying over zero. The outer equality uses an actual quotient relation.
example : (Sheaf.colimSheafificationIso atomicNat).hom.app upperSections
      (colimit.ι upperSections (op 1) oneAtOne) =
    colimit.ι (sheafify atomicNat upperSections) (op 0)
      ((toSheafify atomicNat upperSections).app (op 0) oneAtZero) := by
  have h := ConcreteCategory.congr_hom (colimit.w upperSections (zeroArrow 1).op) oneAtOne
  change colimit.ι upperSections (op 0) oneAtZero = colimit.ι upperSections (op 1) oneAtOne at h
  rw [← h]
  exact ConcreteCategory.congr_hom
    (Sheaf.ι_colimSheafificationIso_hom_app atomicNat upperSections (op 0)) oneAtZero

-- The inverse comparison takes sections in the image of the unit back to their original
-- classes. Reading the labels gives distinct values, so the inverse is not merely tested
-- on a singleton target.
example (n : upperSections.obj (op 0)) :
    readLabel ((Sheaf.colimSheafificationIso atomicNat).inv.app upperSections
      (colimit.ι (sheafify atomicNat upperSections) (op 0)
        ((toSheafify atomicNat upperSections).app (op 0) n))) = n.val := by
  have h := ConcreteCategory.congr_hom
    (Sheaf.toSheafify_ι_colimSheafificationIso_inv_app atomicNat upperSections (op 0)) n
  calc
    _ = readLabel (colimit.ι upperSections (op 0) n) := congrArg readLabel h
    _ = _ := ConcreteCategory.congr_hom
      (colimit.ι_desc (⟨ℕ, labels⟩ : Cocone upperSections) (op 0)) n

-- Two resulting components remain distinct after the actual sheafification and comparison.
example : (Sheaf.colimSheafificationIso atomicNat).hom.app upperSections
      (colimit.ι upperSections (op 0) zeroAtZero) ≠
    (Sheaf.colimSheafificationIso atomicNat).hom.app upperSections
      (colimit.ι upperSections (op 1) oneAtOne) := by
  intro h
  have hinv := congrArg ((Sheaf.colimSheafificationIso atomicNat).inv.app upperSections) h
  have h₀ := ConcreteCategory.congr_hom
    ((Sheaf.colimSheafificationIso atomicNat).app upperSections).hom_inv_id
      (colimit.ι upperSections (op 0) zeroAtZero)
  have h₁ := ConcreteCategory.congr_hom
    ((Sheaf.colimSheafificationIso atomicNat).app upperSections).hom_inv_id
      (colimit.ι upperSections (op 1) oneAtOne)
  have hclasses : colimit.ι upperSections (op 0) zeroAtZero =
      colimit.ι upperSections (op 1) oneAtOne := h₀.symm.trans (hinv.trans h₁)
  have hlabels := congrArg readLabel hclasses
  change (colimit.ι upperSections (op 0) ≫ readLabel) zeroAtZero =
    (colimit.ι upperSections (op 1) ≫ readLabel) oneAtOne at hlabels
  unfold readLabel at hlabels
  rw [colimit.ι_desc, colimit.ι_desc] at hlabels
  exact Nat.zero_ne_one hlabels

end CategoryTheory.ConnectedComponentsSheafificationTests
