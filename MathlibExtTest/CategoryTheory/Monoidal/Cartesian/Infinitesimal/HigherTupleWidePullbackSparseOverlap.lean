/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSparseOverlap
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import Mathlib.Tactic.FinCases

/-!
The blocks `{0,1}`, `{0,1,2}`, and `{0,2}` form a path of overlaps. Factor `0`
occurs in every block, but the first and last blocks are not directly joined.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackSparseOverlapTests

open HigherTupleWidePullbackFactorFamilyTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private def site (a : Fin 3) : Set (Fin 3) :=
  {i | i = 0 ∨ (i = 1 ∧ a ≠ 2) ∨ (i = 2 ∧ a ≠ 0)}

private def edge (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private theorem middle_mem (i : Fin 3) : i ∈ site 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  · exact Or.inr (Or.inr ⟨rfl, by decide⟩)

private theorem connected (i : Fin 3) (a b : {a : Fin 3 // i ∈ site a}) :
    Relation.EqvGen (fun c d : {c : Fin 3 // i ∈ site c} ↦ edge c.val d.val) a b := by
  let center : {c : Fin 3 // i ∈ site c} := ⟨1, middle_mem i⟩
  have walk (v : {c : Fin 3 // i ∈ site c}) :
      Relation.EqvGen (fun c d : {c : Fin 3 // i ∈ site c} ↦ edge c.val d.val) v center := by
    obtain ⟨c, hc⟩ := v
    fin_cases c
    · exact .rel _ _ (Or.inl ⟨rfl, rfl⟩)
    · exact .refl _
    · exact .symm _ _ (.rel _ _ (Or.inr ⟨rfl, rfl⟩))
  exact .trans _ _ _ (walk a) (.symm _ _ (walk b))

private abbrev sitePiece (a : Fin 3) := cone (site a)
private abbrev siteLimit (a : Fin 3) := limiting (site a)
private abbrev siteOverlap (a b : Fin 3) := cone ↥(site a ∩ site b)
private abbrev overlapIsLimit (a b : Fin 3) := limiting ↥(site a ∩ site b)
private abbrev sitePoint (a : Fin 3) : T ⟶ (sitePiece a).pt := input Subtype.val false
private abbrev overlapLeft (a b : Fin 3) (i : (site a ∩ site b : Set (Fin 3))) : site a :=
  ⟨i.val, i.property.1⟩
private abbrev overlapRight (a b : Fin 3) (i : (site a ∩ site b : Set (Fin 3))) : site b :=
  ⟨i.val, i.property.2⟩

private theorem siteBase (a : Fin 3) : sitePoint a ≫ (sitePiece a).base = basePoint :=
  input_base Subtype.val false

private theorem edgeAgreement (a b : Fin 3) (_ : edge a b) :
    sitePoint a ≫ select (overlapLeft a b) = sitePoint b ≫ select (overlapRight a b) := by
  apply WidePullbackCone.IsLimit.hom_ext (overlapIsLimit a b)
  · simp only [Category.assoc, widePullbackTupleFactorMap_base]
    exact (siteBase a).trans (siteBase b).symm
  · intro i
    simp only [Category.assoc, widePullbackTupleFactorMap_π]
    exact (input_factor Subtype.val false (overlapLeft a b i)).trans
      (input_factor Subtype.val false (overlapRight a b i)).symm

private def siteData : WideTupleFactorFamilyData (ringArrows (Fin 3)) 2 2 site sitePiece
    siteOverlap overlapIsLimit T :=
  ⟨basePoint, sitePoint, siteBase,
    widePullbackTupleFactorOverlap_of_connected (ringArrows (Fin 3)) 2 2 site sitePiece
      siteOverlap overlapIsLimit edge connected basePoint sitePoint siteBase edgeAgreement⟩

private theorem siteCover : ∀ i, ∃ a, i ∈ site a := fun i ↦ ⟨1, middle_mem i⟩
private abbrev siteEquiv := widePullbackTupleFactorFamilyEquiv (T := T) (ringArrows (Fin 3)) 2 2
  site sitePiece siteOverlap overlapIsLimit siteCover full fullLimit siteLimit

private abbrev shared : (site 0 ∩ site 2 : Set (Fin 3)) := ⟨0, Or.inl rfl, Or.inl rfl⟩

example : ¬ edge 0 2 := by
  unfold edge
  decide

example : sitePoint 0 ≫ select (overlapLeft 0 2) = sitePoint 2 ≫ select (overlapRight 0 2) :=
  siteData.point_overlap 0 2

private theorem left_read (a b : Fin 3) (i : (site a ∩ site b : Set (Fin 3))) :
    (sitePoint a ≫ select (overlapLeft a b)) ≫ (siteOverlap a b).π i = factorPoint false i.val := by
  rw [Category.assoc, widePullbackTupleFactorMap_π]
  exact input_factor Subtype.val false (overlapLeft a b i)

private theorem right_read (a b : Fin 3) (i : (site a ∩ site b : Set (Fin 3))) :
    (sitePoint b ≫ select (overlapRight a b)) ≫ (siteOverlap a b).π i =
      factorPoint false i.val := by
  rw [Category.assoc, widePullbackTupleFactorMap_π]
  exact input_factor Subtype.val false (overlapRight a b i)

example : mixed ((sitePoint 0 ≫ select (overlapLeft 0 2)) ≫ (siteOverlap 0 2).π shared) = 384 ∧
    mixed ((sitePoint 2 ≫ select (overlapRight 0 2)) ≫ (siteOverlap 0 2).π shared) = 384 := by
  rw [left_read, right_read]
  simp only [mixed, point_coord]
  decide

private abbrev firstEdgeLabel : (site 0 ∩ site 1 : Set (Fin 3)) :=
  ⟨1, Or.inr (Or.inl ⟨rfl, by decide⟩), middle_mem 1⟩
private abbrev secondEdgeLabel : (site 1 ∩ site 2 : Set (Fin 3)) :=
  ⟨2, middle_mem 2, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩

example : mixed ((sitePoint 0 ≫ select (overlapLeft 0 1)) ≫
      (siteOverlap 0 1).π firstEdgeLabel) = 256 ∧
    mixed ((sitePoint 2 ≫ select (overlapRight 1 2)) ≫
      (siteOverlap 1 2).π secondEdgeLabel) = 128 := by
  rw [left_read, right_read]
  simp only [mixed, point_coord]
  decide

private theorem inverse_read (i : Fin 3) :
    siteEquiv.symm siteData ≫ full.π i = factorPoint false i := by
  change glueFamily (ringArrows (Fin 3)) 2 2 site sitePiece siteOverlap overlapIsLimit
    siteCover full fullLimit siteData ≫ full.π i = _
  rw [glueFamily, WidePullbackCone.IsLimit.lift_π]
  unfold chosenLeg
  exact input_factor Subtype.val false ⟨i, Classical.choose_spec (siteCover i)⟩

example : mixed (siteEquiv.symm siteData ≫ full.π 0) = 384 ∧
    mixed (siteEquiv.symm siteData ≫ full.π 1) = 256 ∧
    mixed (siteEquiv.symm siteData ≫ full.π 2) = 128 := by
  rw [inverse_read, inverse_read, inverse_read]
  simp only [mixed, point_coord]
  decide

private def emptySparseData : WideTupleFactorFamilyData (ringArrows (Fin 0)) 2 2 noBlocks
    noPiece noOverlap noOverlapLimit T :=
  ⟨basePoint, isEmptyElim, isEmptyElim,
    widePullbackTupleFactorOverlap_of_connected (ringArrows (Fin 0)) 2 2 noBlocks noPiece
      noOverlap noOverlapLimit (fun _ _ ↦ False) isEmptyElim basePoint isEmptyElim
      isEmptyElim isEmptyElim⟩

example : ((emptyComparison.symm emptySparseData ≫ (cone (Fin 0)).base) ≫
    coord Base 2 2 0) PUnit.unit = 8 := by
  change ((glueFamily (ringArrows (Fin 0)) 2 2 noBlocks noPiece noOverlap noOverlapLimit
    noCover (cone (Fin 0)) (limiting (Fin 0)) emptySparseData ≫ (cone (Fin 0)).base) ≫
    coord Base 2 2 0) PUnit.unit = _
  rw [glueFamily, WidePullbackCone.IsLimit.lift_base]
  change (basePoint ≫ coord Base 2 2 0) PUnit.unit = _
  rw [point_coord]
  decide

end HigherTupleWidePullbackSparseOverlapTests
