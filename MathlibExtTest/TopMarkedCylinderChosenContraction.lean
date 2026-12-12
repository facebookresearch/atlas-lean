/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.TopMarkedCylinder
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Contraction of the top-marked cylinder

The projection to the maximally marked coefficient and the identity on its
maximal copy descend through the same chosen pushout. A nondegenerate edge
on the marked top face obstructs factoring this contraction through the
minimal marking, even as that edge is carried through two cofaces.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace MathlibExtTest.TopMarkedCylinderChosenContraction

open SSet.Marked

private abbrev interval := min (Δ[1] : SSet.{u})
private abbrev degreeOne : Opposite SimplexCategory := Opposite.op ⦋1⦌
private abbrev maximalCoefficient (A : SSet.Marked.{u}) := max A.toSSet
private abbrev upgrade (A : SSet.Marked.{u}) : A ⟶ maximalCoefficient A := toMax (𝟙 A.toSSet)

private theorem cylinderSquare (A : SSet.Marked.{u}) :
    IsPushout (markedCylinderTop A) (upgrade A) (topMarkedCylinderInl A)
      (topMarkedCylinderInr A) :=
  IsPushout.of_isColimit (topMarkedCylinderIsColimit A)

private instance (A : SSet.Marked.{u}) : HasPushout (markedCylinderTop A) (upgrade A) :=
  (cylinderSquare A).hasPushout

private abbrev P (A : SSet.Marked.{u}) := pushout (markedCylinderTop A) (upgrade A)
private def chart (A : SSet.Marked.{u}) : topMarkedCylinder A ≅ P A :=
  (cylinderSquare A).isoPushout

private def projection (A : SSet.Marked.{u}) :
    prod A interval.{u} ⟶ maximalCoefficient A := toMax (prodFst A interval.{u}).hom

private theorem contraction_condition (A : SSet.Marked.{u}) :
    markedCylinderTop A ≫ projection A = upgrade A ≫ 𝟙 (maximalCoefficient A) := by
  apply Hom.ext
  change SSet.ι₁ ≫ CartesianMonoidalCategory.fst A.toSSet (Δ[1] : SSet.{u}) =
    (𝟙 A.toSSet) ≫ 𝟙 A.toSSet
  exact (SSet.ι₁_fst A.toSSet).trans (Category.id_comp _).symm

private def markedContraction (A : SSet.Marked.{u}) :
    topMarkedCylinder A ⟶ maximalCoefficient A :=
  topMarkedCylinderDesc (projection A) (𝟙 _) (contraction_condition A)

private def chosenContraction (A : SSet.Marked.{u}) : P A ⟶ maximalCoefficient A :=
  pushout.desc (projection A) (𝟙 _) (contraction_condition A)

/-- The comparison retains the projection on the product and the identity on the maximal copy. -/
private theorem contraction_comparison (A : SSet.Marked.{u}) :
    (chart A).inv ≫ markedContraction A = chosenContraction A := by
  apply pushout.hom_ext
  · change pushout.inl (markedCylinderTop A) (upgrade A) ≫
        ((cylinderSquare A).isoPushout.inv ≫ markedContraction A) = _
    rw [IsPushout.inl_isoPushout_inv_assoc]
    exact (topMarkedCylinderDesc_inl _ _ _).trans (pushout.inl_desc _ _ _).symm
  · change pushout.inr (markedCylinderTop A) (upgrade A) ≫
        ((cylinderSquare A).isoPushout.inv ≫ markedContraction A) = _
    rw [IsPushout.inr_isoPushout_inv_assoc]
    exact (topMarkedCylinderDesc_inr _ _ _).trans (pushout.inr_desc _ _ _).symm

private def topEdge {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) :
    (topMarkedCylinder A).toSSet _⦋1⦌ := (topMarkedCylinderInr A).hom.app degreeOne edge

private def chosenEdge {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) : (P A).toSSet _⦋1⦌ :=
  (chart A).hom.hom.app degreeOne (topEdge (A := A) edge)

private theorem chosen_edge_inr {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) :
    chosenEdge (A := A) edge =
      (pushout.inr (markedCylinderTop A) (upgrade A)).hom.app degreeOne edge :=
  congrArg (fun k : maximalCoefficient A ⟶ P A => k.hom.app degreeOne edge)
    ((cylinderSquare A).inr_isoPushout_hom)

private theorem chosen_edge_marked {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) :
    chosenEdge (A := A) edge ∈ (P A).marking :=
  (chart A).hom.preserve ((topMarkedCylinderInr A).preserve
    (show edge ∈ (maximalCoefficient A).marking from Set.mem_univ _))

private theorem contracted_edge {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) :
    (chosenContraction A).hom.app degreeOne (chosenEdge (A := A) edge) = edge := by
  rw [chosen_edge_inr]
  exact congrArg (fun k : maximalCoefficient A ⟶ maximalCoefficient A => k.hom.app degreeOne edge)
    (pushout.inr_desc (projection A) (𝟙 _) (contraction_condition A))

private def maximalMap {A B : SSet.Marked.{u}} (f : A ⟶ B) :
    maximalCoefficient A ⟶ maximalCoefficient B := maximal.map f.hom

private def pushoutStep {A B : SSet.Marked.{u}} (f : A ⟶ B) : P A ⟶ P B :=
  pushout.map (markedCylinderTop A) (upgrade A) (markedCylinderTop B) (upgrade B)
    (prodMap f (𝟙 interval.{u})) (maximalMap f) f
    (by
      apply Hom.ext
      ext q z
      rfl)
    (by
      apply Hom.ext
      change 𝟙 _ ≫ f.hom = f.hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])

private theorem pushout_step_edge {A B : SSet.Marked.{u}} (f : A ⟶ B)
    (edge : A.toSSet _⦋1⦌) :
    (pushoutStep f).hom.app degreeOne (chosenEdge (A := A) edge) =
      chosenEdge (A := B) (f.hom.app degreeOne edge) := by
  have leg : pushout.inr (markedCylinderTop A) (upgrade A) ≫ pushoutStep f =
      maximalMap f ≫ pushout.inr (markedCylinderTop B) (upgrade B) :=
    pushout.inr_desc _ _ _
  rw [chosen_edge_inr, chosen_edge_inr]
  exact congrArg (fun k : maximalCoefficient A ⟶ P B => k.hom.app degreeOne edge) leg

private abbrev A (n : ℕ) := min (Δ[n] : SSet.{u})
private def f : A.{u} 1 ⟶ A.{u} 2 := minimal.map (SSet.stdSimplex.δ (1 : Fin 3))
private def g : A.{u} 2 ⟶ A.{u} 3 := minimal.map (SSet.stdSimplex.δ (0 : Fin 4))

private abbrev e₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
private abbrev e₂ : (Δ[2] : SSet.{u}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3))
private abbrev e₃ : (Δ[3] : SSet.{u}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))

private def firstEdge : (A.{u} 1).toSSet _⦋1⦌ := e₁.{u}
private def middleEdge : (A.{u} 2).toSSet _⦋1⦌ := e₂.{u}
private def lastEdge : (A.{u} 3).toSSet _⦋1⦌ := e₃.{u}

private theorem first_step :
    (pushoutStep f.{u}).hom.app degreeOne (chosenEdge (A := A.{u} 1) firstEdge) =
      chosenEdge (A := A.{u} 2) middleEdge := by
  have image : f.{u}.hom.app degreeOne firstEdge.{u} = middleEdge.{u} := by
    change (SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 3))).app degreeOne e₁.{u} = e₂.{u}
    simpa only [Category.id_comp] using (SSet.stdSimplex.objEquiv_symm_comp
      (m := degreeOne) (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).symm
  exact (pushout_step_edge f.{u} firstEdge).trans (congrArg (chosenEdge (A := A.{u} 2)) image)

private theorem second_step :
    (pushoutStep g.{u}).hom.app degreeOne (chosenEdge (A := A.{u} 2) middleEdge) =
      chosenEdge (A := A.{u} 3) lastEdge := by
  have image : g.{u}.hom.app degreeOne middleEdge.{u} = lastEdge.{u} :=
    (SSet.stdSimplex.objEquiv_symm_comp (m := degreeOne)
      (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (0 : Fin 4))).symm
  exact (pushout_step_edge g.{u} middleEdge).trans (congrArg (chosenEdge (A := A.{u} 3)) image)

private def ContractionCheck {n : ℕ} (edge : (Δ[n] : SSet.{u}) _⦋1⦌) : Prop :=
  (chart (A.{u} n)).inv ≫ markedContraction (A.{u} n) = chosenContraction (A.{u} n) ∧
  topEdge (A := A.{u} n) edge ∉ (prod (A.{u} n) interval.{u}).marking ∧
  (chosenContraction (A.{u} n)).hom.app degreeOne (chosenEdge (A := A.{u} n) edge) ∈
    (maximalCoefficient (A.{u} n)).marking ∧
  ∀ r : P (A.{u} n) ⟶ A.{u} n, r ≫ upgrade (A.{u} n) ≠ chosenContraction (A.{u} n)

private theorem check_contraction {n : ℕ} (edge : (Δ[n] : SSet.{u}) _⦋1⦌)
    (distinct : edge 0 ≠ edge 1) : ContractionCheck edge := by
  have unmarked : edge ∉ (A.{u} n).marking := by
    rintro ⟨vertex, equation⟩
    have left := congrArg (fun e : (Δ[n] : SSet.{u}) _⦋1⦌ => e (0 : Fin 2)) equation
    have right := congrArg (fun e : (Δ[n] : SSet.{u}) _⦋1⦌ => e (1 : Fin 2)) equation
    change vertex (0 : Fin 1) = edge 0 at left
    change vertex (0 : Fin 1) = edge 1 at right
    exact distinct (left.symm.trans right)
  refine ⟨contraction_comparison _, fun marked => unmarked marked.1,
    (chosenContraction _).preserve (chosen_edge_marked (A := A.{u} n) edge), ?_⟩
  intro r factors
  let lifted := chosenEdge (A := A.{u} n) edge
  have recovered : r.hom.app degreeOne lifted = edge :=
    (congrArg (fun k : P (A.{u} n) ⟶ maximalCoefficient (A.{u} n) => k.hom.app degreeOne lifted)
      factors).trans (contracted_edge (A := A.{u} n) edge)
  exact unmarked (recovered ▸ r.preserve (chosen_edge_marked (A := A.{u} n) edge))

/-- The marked edge runs through vertices `(0,1)`, `(0,2)`, and `(1,3)` in order. -/
private theorem contraction_regression :
    ContractionCheck e₁.{u} ∧ ContractionCheck e₂.{u} ∧ ContractionCheck e₃.{u} ∧
    (chosenContraction (A.{u} 1)).hom.app degreeOne
      (chosenEdge (A := A.{u} 1) firstEdge) = firstEdge ∧
    (pushoutStep f.{u} ≫ chosenContraction (A.{u} 2)).hom.app degreeOne
      (chosenEdge (A := A.{u} 1) firstEdge) = middleEdge ∧
    ((pushoutStep f.{u} ≫ pushoutStep g.{u}) ≫ chosenContraction (A.{u} 3)).hom.app degreeOne
      (chosenEdge (A := A.{u} 1) firstEdge) = lastEdge := by
  refine ⟨check_contraction e₁.{u} (by decide), check_contraction e₂.{u} (by decide),
    check_contraction e₃.{u} (by decide), contracted_edge (A := A.{u} 1) firstEdge, ?_, ?_⟩
  · exact (congrArg (fun e => (chosenContraction (A.{u} 2)).hom.app degreeOne e) first_step).trans
      (contracted_edge (A := A.{u} 2) middleEdge)
  · have transported := (congrArg (fun e => (pushoutStep g.{u}).hom.app degreeOne e)
      first_step).trans second_step
    exact (congrArg (fun e => (chosenContraction (A.{u} 3)).hom.app degreeOne e) transported).trans
      (contracted_edge (A := A.{u} 3) lastEdge)

end MathlibExtTest.TopMarkedCylinderChosenContraction
