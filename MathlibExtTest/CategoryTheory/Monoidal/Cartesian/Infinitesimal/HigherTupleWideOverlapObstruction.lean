/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideOverlapObstruction
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-!
Both selected edges join two blocks sharing factor `1`. The two edge components use
different lifts of that factor over the same base, with all other factor values fixed.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackOverlapObstructionTests

open HigherTupleWidePullbackFactorFamilyTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private def edge (a b : Fin 4) : Prop := (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)
private def side (a : Fin 4) : Bool := decide (a.val < 2)
private def site (a : Fin 4) : Set (Fin 3) :=
  {i | i = 1 ∨ i = (if a = 0 ∨ a = 2 then 0 else 2)}

private theorem edge_side (a b : Fin 4) (h : edge a b) : side a = side b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private abbrev a₀ : {a : Fin 4 // (1 : Fin 3) ∈ site a} := ⟨0, Or.inl rfl⟩
private abbrev b₀ : {a : Fin 4 // (1 : Fin 3) ∈ site a} := ⟨2, Or.inl rfl⟩

private theorem disconnected : ¬ Relation.EqvGen
    (fun a b : {a : Fin 4 // (1 : Fin 3) ∈ site a} ↦ edge a.val b.val) a₀ b₀ := by
  have read_side {a b : {a : Fin 4 // (1 : Fin 3) ∈ site a}}
      (h : Relation.EqvGen (fun a b ↦ edge a.val b.val) a b) : side a.val = side b.val := by
    induction h with
    | rel a b h => exact edge_side a.val b.val h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro h
  have he := read_side h
  change true = false at he
  cases he

private abbrev sitePiece (a : Fin 4) := cone (site a)
private abbrev siteLimit (a : Fin 4) := limiting (site a)
private abbrev siteOverlap (a b : Fin 4) := cone ↥(site a ∩ site b)
private abbrev siteOverlapLimit (a b : Fin 4) := limiting ↥(site a ∩ site b)
private abbrev localPoint (a : Fin 4) : T ⟶ (sitePiece a).pt := input Subtype.val (side a)
private abbrev pickLeft (a b : Fin 4) (i : (site a ∩ site b : Set (Fin 3))) : site a :=
  ⟨i.val, i.property.1⟩
private abbrev pickRight (a b : Fin 4) (i : (site a ∩ site b : Set (Fin 3))) : site b :=
  ⟨i.val, i.property.2⟩
private abbrev shared (a b : Fin 4) : (site a ∩ site b : Set (Fin 3)) :=
  ⟨1, Or.inl rfl, Or.inl rfl⟩

private theorem same_base (a : Fin 4) : localPoint a ≫ (sitePiece a).base = basePoint :=
  input_base Subtype.val (side a)

private theorem left_read (a b : Fin 4) (i : (site a ∩ site b : Set (Fin 3))) :
    (localPoint a ≫ select (pickLeft a b)) ≫ (siteOverlap a b).π i =
      factorPoint (side a) i.val := by
  rw [Category.assoc, widePullbackTupleFactorMap_π]
  exact input_factor Subtype.val (side a) (pickLeft a b i)

private theorem right_read (a b : Fin 4) (i : (site a ∩ site b : Set (Fin 3))) :
    (localPoint b ≫ select (pickRight a b)) ≫ (siteOverlap a b).π i =
      factorPoint (side b) i.val := by
  rw [Category.assoc, widePullbackTupleFactorMap_π]
  exact input_factor Subtype.val (side b) (pickRight a b i)

private theorem agrees (a b : Fin 4) (h : edge a b) :
    localPoint a ≫ select (pickLeft a b) = localPoint b ≫ select (pickRight a b) := by
  apply WidePullbackCone.IsLimit.hom_ext (siteOverlapLimit a b)
  · simp only [Category.assoc, widePullbackTupleFactorMap_base]
    exact (same_base a).trans (same_base b).symm
  · intro i
    rw [left_read, right_read, edge_side a b h]

example : localPoint 0 ≫ select (pickLeft 0 1) = localPoint 1 ≫ select (pickRight 0 1) ∧
    localPoint 2 ≫ select (pickLeft 2 3) = localPoint 3 ≫ select (pickRight 2 3) :=
  ⟨agrees 0 1 (Or.inl ⟨rfl, rfl⟩), agrees 2 3 (Or.inr ⟨rfl, rfl⟩)⟩

example : ((localPoint 0 ≫ (sitePiece 0).base) ≫ coord Base 2 2 0) PUnit.unit = 8 ∧
    ((localPoint 2 ≫ (sitePiece 2).base) ≫ coord Base 2 2 0) PUnit.unit = 8 := by
  rw [same_base 0, same_base 2, point_coord]
  decide

private theorem different_lifts : factorPoint true 1 ≠ factorPoint false 1 := by
  intro h
  have hm := congrArg mixed h
  simp only [mixed, point_coord] at hm
  exact (by decide : values true 1 0 * values true 1 1 ≠
    values false 1 0 * values false 1 1) hm

example : mixed ((localPoint 0 ≫ select (pickLeft 0 2)) ≫
      (siteOverlap 0 2).π (shared 0 2)) = 384 ∧
    mixed ((localPoint 2 ≫ select (pickRight 0 2)) ≫
      (siteOverlap 0 2).π (shared 0 2)) = 256 := by
  rw [left_read, right_read]
  simp only [mixed, point_coord]
  decide

example : localPoint 0 ≫ select (pickLeft 0 2) ≠ localPoint 2 ≫ select (pickRight 0 2) := by
  intro h
  have he := congrArg (fun z : T ⟶ (siteOverlap 0 2).pt ↦ z ≫ (siteOverlap 0 2).π (shared 0 2)) h
  rw [left_read, right_read] at he
  exact different_lifts he

example : ¬ ∃ z : T ⟶ full.pt,
    ∀ a, z ≫ select (Subtype.val : site a → Fin 3) = localPoint a := by
  rintro ⟨z, hz⟩
  have read (a : Fin 4) : z ≫ full.π 1 = factorPoint (side a) 1 := by
    let i : site a := ⟨1, Or.inl rfl⟩
    have h := congrArg (fun g : T ⟶ (sitePiece a).pt ↦ g ≫ (sitePiece a).π i) (hz a)
    have hp : localPoint a ≫ (sitePiece a).π i = factorPoint (side a) 1 :=
      input_factor Subtype.val (side a) i
    have he : z ≫ full.π 1 = localPoint a ≫ (sitePiece a).π i := by
      simpa only [Category.assoc, widePullbackTupleFactorMap_π, i] using h
    exact he.trans hp
  exact different_lifts ((read 0).symm.trans (read 2))

example : ∃ pts : ∀ a, T ⟶ (sitePiece a).pt,
    (∀ a, pts a ≫ (sitePiece a).base = basePoint) ∧
      ¬ ∃ z : T ⟶ full.pt, ∀ a, z ≫ select (Subtype.val : site a → Fin 3) = pts a := by
  obtain ⟨pts, hbase, _, hnot⟩ := exists_nongluing_of_disconnected_label (ringArrows (Fin 3))
    2 2 site sitePiece siteOverlap siteLimit siteOverlapLimit full edge 1 a₀ b₀ disconnected
    basePoint (factorPoint false) (point_over false) (factorPoint true 1) (point_over true 1)
    different_lifts
  exact ⟨pts, hbase, hnot⟩

end HigherTupleWidePullbackOverlapObstructionTests
