/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroComponentEdgeChange
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroSparseComponentChoices
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamilyTests
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
Adding the edge `1 → 2` joins the component of blocks `0,1` with block `2` at label `0`.
Over base `4`, the choices with second coordinates `12` and `8` no longer agree, whereas
choosing `8` at both components gives a family for the enlarged edge relation.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroComponentEdgeChangeTest

open SquareZeroWideFactorFamilyTests (A F I D proj f arrows W select disk_coord read_native
  native_factor)
open SquareZeroSparseComponentChoicesTest (blocks edges block inter left right overlap cls
  point coordinate family e constantFamily constantFullPoint)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def added (a b : I) : Prop := edges a b ∨ (a = 1 ∧ b = 2)
private theorem incl (a b : I) (edge : edges a b) : added a b := Or.inl edge
private abbrev nativeCone (a b : I) : WidePullbackCone (arrows (inter a b)) :=
  limit.cone _

private def paddedCone (a b : I) : WidePullbackCone (arrows (inter a b)) :=
  WidePullbackCone.mk
    ((↾Prod.fst : W (inter a b) × PUnit ⟶ W (inter a b)) ≫ (nativeCone a b).base)
    (fun j ↦ (↾Prod.fst : W (inter a b) × PUnit ⟶ W (inter a b)) ≫ (nativeCone a b).π j)
    (fun j ↦ by rw [Category.assoc, (nativeCone a b).condition])

private def paddedLimit (a b : I) : IsLimit (paddedCone a b) := by
  let toNative : (paddedCone a b).pt ≅ (nativeCone a b).pt :=
    { hom := ↾Prod.fst
      inv := ↾fun x ↦ (x, PUnit.unit)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨⟩⟩
        rfl
      inv_hom_id := rfl }
  exact IsLimit.ofIsoLimit (limit.isLimit _) (WidePullbackCone.ext toNative rfl (fun _ ↦ rfl)).symm

private theorem moreOverlap (a b : I) (_ : added a b) :
    HasWidePullback (D A) (fun _ : (blocks a ∩ blocks b : Set I) ↦ D F) (arrows (inter a b)) :=
  HasLimit.mk ⟨paddedCone a b, paddedLimit a b⟩

private abbrev qmap : Quotient (SquareZeroSparseComponentChoicesTest.Cmp 0) →
    Quotient (Relation.EqvGen.setoid
      (fun a b : SquareZeroSparseComponentChoicesTest.Occ 0 ↦ added a.val b.val)) :=
  Quotient.map id (Relation.EqvGen.mono (fun a b edge ↦ incl a.val b.val edge))

example : cls 0 1 ≠ cls 0 2 := by
  intro h
  have he := SquareZeroSparseComponentChoicesTest.mark 0 (Quotient.exact h)
  exact (by decide : (1 : I) ≠ 2) (he.mpr rfl)

example : qmap (cls 0 1) = qmap (cls 0 2) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))

private theorem failedAgreement :
    letI := moreOverlap 1 2 (Or.inr ⟨rfl, rfl⟩)
    point 1 ≫ select (block 1) (left 1 2) ≠ point 2 ≫ select (block 2) (right 1 2) := by
  let := moreOverlap 1 2 (Or.inr ⟨rfl, rfl⟩)
  intro eq
  let j : (blocks 1 ∩ blocks 2 : Set I) := ⟨0, trivial, trivial⟩
  have he := congrArg (fun p : PUnit ⟶ W (inter 1 2) ↦
    (p ≫ WidePullback.π (arrows (inter 1 2)) j ≫ ι F) PUnit.unit) eq
  simp only [select, Category.assoc, WidePullback.lift_π_assoc, ← Category.assoc (point 1),
    ← Category.assoc (point 2), native_factor, disk_coord] at he
  exact (by decide : ((4, 12) : F) ≠ (4, 8)) he

private abbrev base := SquareZeroWideFactorFamilyTests.disk (4 : A)
  SquareZeroWideFactorFamilyTests.sq4

private def surviving : {p : (∀ a : I, PUnit ⟶ W (block a)) //
    (∀ a, p a ≫ WidePullback.base (arrows (block a)) = base) ∧
      ∀ a b (edge : added a b),
        letI := moreOverlap a b edge
        p a ≫ select (block a) (left a b) = p b ≫ select (block b) (right a b)} := by
  refine ⟨fun a ↦ constantFullPoint ≫ select id (block a), ?_, ?_⟩
  · intro a
    simp only [constantFullPoint, select, Category.assoc, WidePullback.lift_base]
  · intro a b edge
    let := moreOverlap a b edge
    apply WidePullback.hom_ext (arrows (inter a b))
    · intro j
      simp only [select, Category.assoc, WidePullback.lift_π]
    · simp only [select, Category.assoc, WidePullback.lift_base]

example : ¬ ∃ p,
    diskWideForgetEdgeAgreements f blocks incl overlap moreOverlap base p = family := by
  rintro ⟨p, hp⟩
  have same := congrArg Subtype.val hp
  change p.val = point at same
  have he := p.property.2 1 2 (Or.inr ⟨rfl, rfl⟩)
  rw [same] at he
  exact failedAgreement he

private theorem survivingRestricts :
    diskWideForgetEdgeAgreements f blocks incl overlap moreOverlap base surviving =
      constantFamily := by
  apply Subtype.ext
  funext a
  change constantFullPoint ≫ select id (block a) = _
  change constantFullPoint ≫ select id (block a) =
    WidePullback.lift (arrows := arrows (block a)) base
      (fun j ↦ (SquareZeroSparseComponentChoicesTest.constantChoices j.val (cls j.val a)).val)
      (fun j ↦ (SquareZeroSparseComponentChoicesTest.constantChoices j.val (cls j.val a)).property)
  apply WidePullback.hom_ext (arrows (block a))
  · intro j
    simp only [select, Category.assoc, WidePullback.lift_π, constantFullPoint,
      SquareZeroSparseComponentChoicesTest.constantChoices]
  · simp only [select, Category.assoc, WidePullback.lift_base, constantFullPoint]

example : ∃ p, diskWideForgetEdgeAgreements f blocks incl overlap moreOverlap base p =
    constantFamily := by
  apply (diskWideForgetEdgeAgreements_image_iff f blocks incl overlap moreOverlap base
    constantFamily).mpr
  intro i c d
  dsimp only
  intro _
  change e (e.symm SquareZeroSparseComponentChoicesTest.constantChoices) i c =
    e (e.symm SquareZeroSparseComponentChoicesTest.constantChoices) i d
  rw [e.apply_symm_apply]
  rfl

example : diskWideForgetEdgeAgreements f blocks incl overlap moreOverlap base surviving =
    constantFamily := survivingRestricts

example : ((e (diskWideForgetEdgeAgreements f blocks incl overlap moreOverlap base surviving)
      0 (cls 0 1)).val ≫ ι F) PUnit.unit = (4, 8) ∧
    ((e (diskWideForgetEdgeAgreements f blocks incl overlap moreOverlap base surviving)
      0 (cls 0 2)).val ≫ ι F) PUnit.unit = (4, 8) := by
  have read (a : I) : ((e (diskWideForgetEdgeAgreements f blocks incl overlap moreOverlap base
      surviving) 0 (cls 0 a)).val ≫ ι F) PUnit.unit = (4, 8) := by
    change ((constantFullPoint ≫ select id (block a) ≫
      WidePullback.π (arrows (block a)) ⟨0, trivial⟩ ≫ ι F) PUnit.unit) = _
    simp only [select, constantFullPoint, WidePullback.lift_π_assoc]
    exact ConcreteCategory.congr_hom (disk_coord ((4, coordinate 2) : F)
      (Prod.ext SquareZeroWideFactorFamilyTests.sq4 (SquareZeroSparseComponentChoicesTest.sq 2)))
      PUnit.unit
  exact ⟨read 1, read 2⟩

example (a : I) :
    ((diskWideComponentChoicesEquiv f blocks added moreOverlap base surviving 0
      (qmap (cls 0 a))).val ≫ ι F) PUnit.unit = (4, 8) := by
  change ((constantFullPoint ≫ select id (block a) ≫
    WidePullback.π (arrows (block a)) ⟨0, trivial⟩ ≫ ι F) PUnit.unit) = _
  simp only [select, constantFullPoint, WidePullback.lift_π_assoc]
  exact ConcreteCategory.congr_hom (disk_coord ((4, coordinate 2) : F)
    (Prod.ext SquareZeroWideFactorFamilyTests.sq4 (SquareZeroSparseComponentChoicesTest.sq 2)))
    PUnit.unit

private abbrev retainedFactor : (blocks 0 ∩ blocks 1 : Set I) := ⟨0, trivial, trivial⟩

private def throughPadded : PUnit ⟶ (paddedCone 0 1).pt :=
  (surviving.val 0 ≫ select (block 0) (left 0 1)) ≫
    WidePullbackCone.IsLimit.lift (paddedLimit 0 1) (nativeCone 0 1).base
      (nativeCone 0 1).π (nativeCone 0 1).condition

example : (throughPadded ≫ (paddedCone 0 1).base ≫ ι A) PUnit.unit = 4 ∧
    (throughPadded ≫ (paddedCone 0 1).π retainedFactor ≫ ι F) PUnit.unit = (4, 8) := by
  constructor
  · simp only [throughPadded, surviving, Category.assoc, WidePullbackCone.IsLimit.lift_base_assoc]
    change (constantFullPoint ≫ select id (block 0) ≫ select (block 0) (left 0 1) ≫
      WidePullback.base (arrows (inter 0 1)) ≫ ι A) PUnit.unit = _
    simp only [select, constantFullPoint, WidePullback.lift_base_assoc]
    exact ConcreteCategory.congr_hom
      (disk_coord (4 : A) SquareZeroWideFactorFamilyTests.sq4) PUnit.unit
  · simp only [throughPadded, surviving, Category.assoc, WidePullbackCone.IsLimit.lift_π_assoc]
    change (constantFullPoint ≫ select id (block 0) ≫ select (block 0) (left 0 1) ≫
      WidePullback.π (arrows (inter 0 1)) retainedFactor ≫ ι F) PUnit.unit = _
    simp only [select, constantFullPoint, WidePullback.lift_π_assoc]
    exact ConcreteCategory.congr_hom (disk_coord ((4, coordinate 2) : F)
      (Prod.ext SquareZeroWideFactorFamilyTests.sq4 (SquareZeroSparseComponentChoicesTest.sq 2)))
      PUnit.unit

example (q : Quotient (SquareZeroSparseComponentChoicesTest.Cmp 0)) :
    e (diskWideForgetEdgeAgreements f blocks incl overlap moreOverlap base surviving) 0 q =
      diskWideComponentChoicesEquiv f blocks added moreOverlap base surviving 0 (qmap q) :=
  diskWideComponentChoices_forgetEdgeAgreements f blocks incl overlap moreOverlap base surviving 0 q

end SquareZeroComponentEdgeChangeTest
