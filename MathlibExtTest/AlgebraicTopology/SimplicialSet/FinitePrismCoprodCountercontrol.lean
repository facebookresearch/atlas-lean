/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.FinitePrismRetractions
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-! Equal factor-leg composites need not distinguish the two middle-face retractions. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory Limits FinitePrismRetractions
open scoped Simplicial

namespace FinitePrismCoprodCountercontrol

/-- The middle of the factorization of `X ⟶ Y` retains `X` as the second summand. -/
def middle : Arrow SSet.{u} ⥤ SSet.{u} where
  obj arrow := arrow.right ⨿ arrow.left
  map square := coprod.map square.right square.left
  map_id arrow := by
    change coprod.map (𝟙 arrow.right) (𝟙 arrow.left) = 𝟙 (arrow.right ⨿ arrow.left)
    exact coprod.map_id_id
  map_comp first second := by
    change coprod.map (first.right ≫ second.right) (first.left ≫ second.left) =
      coprod.map first.right first.left ≫ coprod.map second.right second.left
    simp only [coprod.map_map]

/-- The left factor uses the target summand, not the retained source summand. -/
def leftLeg : (Arrow.leftFunc : Arrow SSet.{u} ⥤ SSet.{u}) ⟶ middle.{u} where
  app arrow := arrow.hom ≫ coprod.inl
  naturality arrow next square := by
    change square.left ≫ (next.hom ≫ coprod.inl) =
      (arrow.hom ≫ coprod.inl) ≫ coprod.map square.right square.left
    simp only [Category.assoc, coprod.inl_map, Arrow.w_assoc]

/-- The right factor is the identity on the target summand and the original arrow on the source. -/
def rightLeg : middle.{u} ⟶ (Arrow.rightFunc : Arrow SSet.{u} ⥤ SSet.{u}) where
  app arrow := coprod.desc (𝟙 arrow.right) arrow.hom
  naturality arrow next square := by
    change coprod.map square.right square.left ≫ coprod.desc (𝟙 next.right) next.hom =
      coprod.desc (𝟙 arrow.right) arrow.hom ≫ square.right
    apply coprod.hom_ext
    · simp only [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc,
        Category.comp_id, Category.id_comp]
    · simp only [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, Arrow.w]

/-- This factorization imposes no morphism-class constraints on either leg. -/
def factors : MorphismProperty.FunctorialFactorizationData (C := SSet.{u}) ⊤ ⊤ where
  Z := middle
  i := leftLeg
  p := rightLeg
  fac := by
    apply NatTrans.ext
    funext arrow
    change (arrow.hom ≫ coprod.inl) ≫ coprod.desc (𝟙 arrow.right) arrow.hom = arrow.hom
    simp only [Category.assoc, coprod.inl_desc, Category.comp_id]
  hi arrow := MorphismProperty.top_apply (leftLeg.app arrow)
  hp arrow := MorphismProperty.top_apply (rightLeg.app arrow)

variable {P₀ P₁ : SSet.{u}}
  {t : (Δ[1] : SSet.{u}) ⟶ P₀} {s : P₀ ⟶ P₁} {b : (Δ[2] : SSet.{u}) ⟶ P₁}
  (square : IsPushout t face s b)

abbrev attachMiddle : (P₀ ⨿ (Δ[1] : SSet.{u})) ⟶ (P₁ ⨿ (Δ[2] : SSet.{u})) :=
  factors.{u}.mapZ (attach square)

abbrev zeroMiddle : (P₁ ⨿ (Δ[2] : SSet.{u})) ⟶ (P₀ ⨿ (Δ[1] : SSet.{u})) :=
  factors.{u}.mapZ (retractZero square)

abbrev oneMiddle : (P₁ ⨿ (Δ[2] : SSet.{u})) ⟶ (P₀ ⨿ (Δ[1] : SSet.{u})) :=
  factors.{u}.mapZ (retractOne square)

theorem attachMiddle_summands :
    (coprod.inl ≫ attachMiddle square = s ≫ coprod.inl) ∧
    (coprod.inr ≫ attachMiddle square = face.{u} ≫ coprod.inr) :=
  ⟨coprod.inl_map s face.{u}, coprod.inr_map s face.{u}⟩

theorem zeroMiddle_summands :
    (coprod.inl ≫ zeroMiddle square = (retractZero square).right ≫ coprod.inl) ∧
    (coprod.inr ≫ zeroMiddle square = backZero.{u} ≫ coprod.inr) :=
  ⟨coprod.inl_map (retractZero square).right backZero.{u},
    coprod.inr_map (retractZero square).right backZero.{u}⟩

theorem oneMiddle_summands :
    (coprod.inl ≫ oneMiddle square = (retractOne square).right ≫ coprod.inl) ∧
    (coprod.inr ≫ oneMiddle square = backOne.{u} ≫ coprod.inr) :=
  ⟨coprod.inl_map (retractOne square).right backOne.{u},
    coprod.inr_map (retractOne square).right backOne.{u}⟩

theorem attachMiddle_zeroMiddle : attachMiddle square ≫ zeroMiddle square = 𝟙 _ := by
  change middle.{u}.map (attach square) ≫ middle.{u}.map (retractZero square) = 𝟙 _
  rw [← CategoryTheory.Functor.map_comp, attach_retractZero, CategoryTheory.Functor.map_id]

theorem attachMiddle_oneMiddle : attachMiddle square ≫ oneMiddle square = 𝟙 _ := by
  change middle.{u}.map (attach square) ≫ middle.{u}.map (retractOne square) = 𝟙 _
  rw [← CategoryTheory.Functor.map_comp, attach_retractOne, CategoryTheory.Functor.map_id]

/-- At a terminal old stage, the two composites with either factor leg agree. -/
theorem factorLegs_eq_of_terminal (terminal : IsTerminal P₀) :
    (leftLeg.app (Arrow.mk b) ≫ zeroMiddle square =
      leftLeg.app (Arrow.mk b) ≫ oneMiddle square) ∧
    (zeroMiddle square ≫ rightLeg.app (Arrow.mk t) =
      oneMiddle square ≫ rightLeg.app (Arrow.mk t)) := by
  have sameRight : (retractZero square).right = (retractOne square).right :=
    terminal.hom_ext _ _
  have sameToOld : backZero.{u} ≫ t = backOne.{u} ≫ t := terminal.hom_ext _ _
  constructor
  · change (b ≫ coprod.inl) ≫ zeroMiddle square = (b ≫ coprod.inl) ≫ oneMiddle square
    simp only [Category.assoc, (zeroMiddle_summands square).1,
      (oneMiddle_summands square).1, sameRight]
  · change coprod.map (retractZero square).right backZero.{u} ≫ coprod.desc (𝟙 P₀) t =
      coprod.map (retractOne square).right backOne.{u} ≫ coprod.desc (𝟙 P₀) t
    simp only [coprod.map_desc, sameRight, sameToOld]

/-- On the source coprojection the middle maps recover the two different codegeneracies. -/
theorem sourceSummand_separates :
    (coprod.inr : (Δ[2] : SSet.{u}) ⟶ (P₁ ⨿ Δ[2])) ≫ zeroMiddle square ≠
      coprod.inr ≫ oneMiddle square := by
  let vertexZero : P₀ ⟶ (Δ[1] : SSet.{u}) :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  let readSource : (P₀ ⨿ (Δ[1] : SSet.{u})) ⟶ Δ[1] := coprod.desc vertexZero (𝟙 _)
  have readSource_inr : coprod.inr ≫ readSource = 𝟙 (Δ[1] : SSet.{u}) :=
    coprod.inr_desc vertexZero (𝟙 _)
  intro same
  have sameRead := congrArg (fun leg : (Δ[2] : SSet.{u}) ⟶ (P₀ ⨿ Δ[1]) => leg ≫ readSource) same
  rw [(zeroMiddle_summands square).2, (oneMiddle_summands square).2] at sameRead
  have sameCodegeneracy : backZero.{u} = backOne.{u} := by
    simpa only [Category.assoc, readSource_inr, Category.comp_id] using sameRead
  have sameOrdinal : SimplexCategory.σ (0 : Fin 2) = SimplexCategory.σ (1 : Fin 2) :=
    (SSet.stdSimplex.{u}).map_injective sameCodegeneracy
  have sameVertex :=
    congrArg (fun map : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ => map (1 : Fin 3)) sameOrdinal
  simp only [SimplexCategory.σ_apply] at sameVertex
  exact (by decide : (0 : Fin 2).predAbove (1 : Fin 3) ≠ (1 : Fin 2).predAbove (1 : Fin 3))
    sameVertex

theorem zeroMiddle_ne_oneMiddle : zeroMiddle square ≠ oneMiddle square := by
  intro same
  exact sourceSummand_separates square (congrArg (fun map => coprod.inr ≫ map) same)

end FinitePrismCoprodCountercontrol
