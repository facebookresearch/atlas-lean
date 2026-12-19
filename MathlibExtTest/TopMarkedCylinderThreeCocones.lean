/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.TopMarkedCylinderFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The top-marked cylinder and the chosen pushout map

The actual marked cylinder map and the stock map between the pushouts of
its two defining spans agree under their canonical cocone charts.
-/

set_option autoImplicit false
set_option linter.privateModule false
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace MathlibExtTest.TopMarkedCylinderChosenPushout

open SSet.Marked

private abbrev upgrade (A : SSet.Marked.{u}) : A ⟶ max A.toSSet :=
  toMax (𝟙 A.toSSet)

private theorem cylinder_pushout (A : SSet.Marked.{u}) :
    IsPushout (markedCylinderTop A) (upgrade A) (topMarkedCylinderInl A)
      (topMarkedCylinderInr A) :=
  IsPushout.of_isColimit (topMarkedCylinderIsColimit A)

private instance cylinder_hasPushout (A : SSet.Marked.{u}) :
    HasPushout (markedCylinderTop A) (upgrade A) :=
  (cylinder_pushout A).hasPushout

private def chart (A : SSet.Marked.{u}) :
    topMarkedCylinder A ≅ pushout (markedCylinderTop A) (upgrade A) :=
  (cylinder_pushout A).isoPushout

private theorem top_square {A B : SSet.Marked.{u}} (f : A ⟶ B) :
    markedCylinderTop A ≫ prodMap f (𝟙 (min (Δ[1] : SSet.{u}))) =
      f ≫ markedCylinderTop B := by
  apply Hom.ext
  ext q z
  rfl

private def maximalLegMap {A B : SSet.Marked.{u}} (f : A ⟶ B) :
    max A.toSSet ⟶ max B.toSSet :=
  maximal.map f.hom

private theorem maximal_leg_naturality {A B : SSet.Marked.{u}} (f : A ⟶ B) :
    maximalLegMap f ≫ topMarkedCylinderInr B =
      topMarkedCylinderInr A ≫ topMarkedCylinderMap f :=
  topMarkedCylinderInr_natural f

private theorem upgrade_square {A B : SSet.Marked.{u}} (f : A ⟶ B) :
    upgrade A ≫ maximalLegMap f = f ≫ upgrade B := by
  apply Hom.ext
  change 𝟙 _ ≫ f.hom = f.hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private def stockMap {A B : SSet.Marked.{u}} (f : A ⟶ B) :
    pushout (markedCylinderTop A) (upgrade A) ⟶ pushout (markedCylinderTop B) (upgrade B) :=
  pushout.map (markedCylinderTop A) (upgrade A) (markedCylinderTop B) (upgrade B)
    (prodMap f (𝟙 (min (Δ[1] : SSet.{u})))) (maximalLegMap f) f
    (top_square f) (upgrade_square f)

/-- The chosen-cocone charts identify the two whole cylinder maps. -/
private theorem whole_map_comparison {A B : SSet.Marked.{u}} (f : A ⟶ B) :
    (chart A).hom ≫ stockMap f = topMarkedCylinderMap f ≫ (chart B).hom := by
  apply (cylinder_pushout A).hom_ext
  · calc
      topMarkedCylinderInl A ≫ ((chart A).hom ≫ stockMap f) =
          prodMap f (𝟙 (min (Δ[1] : SSet.{u}))) ≫
            pushout.inl (markedCylinderTop B) (upgrade B) := by
        change topMarkedCylinderInl A ≫ ((cylinder_pushout A).isoPushout.hom ≫ stockMap f) = _
        rw [IsPushout.inl_isoPushout_hom_assoc, stockMap, pushout.inl_desc]
      _ = topMarkedCylinderInl A ≫ (topMarkedCylinderMap f ≫ (chart B).hom) := by
        change _ = topMarkedCylinderInl A ≫
          (topMarkedCylinderMap f ≫ (cylinder_pushout B).isoPushout.hom)
        rw [← Category.assoc, ← topMarkedCylinderInl_natural, Category.assoc,
          IsPushout.inl_isoPushout_hom]
  · calc
      topMarkedCylinderInr A ≫ ((chart A).hom ≫ stockMap f) =
          maximalLegMap f ≫ pushout.inr (markedCylinderTop B) (upgrade B) := by
        change topMarkedCylinderInr A ≫ ((cylinder_pushout A).isoPushout.hom ≫ stockMap f) = _
        rw [IsPushout.inr_isoPushout_hom_assoc, stockMap, pushout.inr_desc]
      _ = topMarkedCylinderInr A ≫ (topMarkedCylinderMap f ≫ (chart B).hom) := by
        change _ = topMarkedCylinderInr A ≫
          (topMarkedCylinderMap f ≫ (cylinder_pushout B).isoPushout.hom)
        rw [← Category.assoc, ← maximal_leg_naturality, Category.assoc,
          IsPushout.inr_isoPushout_hom]

private abbrev middle : min (Δ[1] : SSet.{u}) ⟶ min Δ[2] :=
  minimal.map (SSet.stdSimplex.δ (1 : Fin 3))

example : ¬ IsIso middle.{u} := by
  intro h
  have : IsIso middle.{u} := h
  have hForget : IsIso (SSet.Marked.forget.{u}.map middle.{u}) := inferInstance
  have : IsIso (SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 3))) := hForget
  have : IsIso (SimplexCategory.δ (1 : Fin 3)) :=
    isIso_of_reflects_iso (SimplexCategory.δ (1 : Fin 3)) SSet.stdSimplex.{u}
  exact (by decide : (1 : ℕ) ≠ 2) (SimplexCategory.eq_of_isIso (SimplexCategory.δ (1 : Fin 3)))

/-- Read back the entire induced map on the minimally marked middle coface. -/
example : (chart (min (Δ[1] : SSet.{u}))).hom ≫ stockMap middle ≫
    (chart (min (Δ[2] : SSet.{u}))).inv = topMarkedCylinderMap middle := by
  rw [← Category.assoc, whole_map_comparison, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-! ## Transport of one top edge through three chosen cocones -/

private abbrev finalFace : min (Δ[2] : SSet.{u}) ⟶ min Δ[3] :=
  minimal.map (SSet.stdSimplex.δ (0 : Fin 4))

private abbrev middleOrdinal : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (1 : Fin 3)
private abbrev finalOrdinal : ⦋2⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (0 : Fin 4)

private abbrev intervalSimplex : Opposite SimplexCategory := Opposite.op ⦋1⦌

private def edge1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
private def edge2 : (Δ[2] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm middleOrdinal
private def edge3 : (Δ[3] : SSet.{u}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (middleOrdinal ≫ finalOrdinal)

/-- The second arrow is also a genuine nonisomorphism on the marked carrier. -/
example : ¬ IsIso finalFace.{u} := by
  intro h
  have : IsIso finalFace.{u} := h
  have hForget : IsIso (SSet.Marked.forget.{u}.map finalFace.{u}) := inferInstance
  have : IsIso (SSet.stdSimplex.{u}.map finalOrdinal) := hForget
  have : IsIso finalOrdinal := isIso_of_reflects_iso finalOrdinal SSet.stdSimplex.{u}
  exact (by decide : (2 : ℕ) ≠ 3) (SimplexCategory.eq_of_isIso finalOrdinal)

/-- The vertex values of the same edge before, between, and after the two maps. -/
example : (edge1.{u} 0, edge1.{u} 1) = (0, 1) ∧
    (edge2.{u} 0, edge2.{u} 1) = (0, 2) ∧ (edge3.{u} 0, edge3.{u} 1) = (1, 3) := by
  exact ⟨rfl, rfl, rfl⟩

private abbrev A1 := min (Δ[1] : SSet.{u})
private abbrev A2 := min (Δ[2] : SSet.{u})
private abbrev A3 := min (Δ[3] : SSet.{u})

private def carried1 : A1.{u}.toSSet _⦋1⦌ := edge1.{u}
private def carried2 : A2.{u}.toSSet _⦋1⦌ := edge2.{u}
private def carried3 : A3.{u}.toSSet _⦋1⦌ := edge3.{u}

private theorem middle_edge_value :
    middle.{u}.hom.app intervalSimplex carried1.{u} = carried2.{u} := by
  change (SSet.stdSimplex.{u}.map middleOrdinal).app intervalSimplex edge1.{u} = edge2.{u}
  simpa only [edge1, edge2, Category.id_comp] using
    (SSet.stdSimplex.objEquiv_symm_comp (m := intervalSimplex) (𝟙 ⦋1⦌) middleOrdinal).symm

private theorem final_edge_value :
    finalFace.{u}.hom.app intervalSimplex carried2.{u} = carried3.{u} :=
  (SSet.stdSimplex.objEquiv_symm_comp (m := intervalSimplex) middleOrdinal finalOrdinal).symm

private def topEdge {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) :
    (topMarkedCylinder A).toSSet _⦋1⦌ :=
  (topMarkedCylinderInr A).hom.app intervalSimplex edge

private def chosenEdge {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) :
    (pushout (markedCylinderTop A) (upgrade A)).toSSet _⦋1⦌ :=
  (chart A).hom.hom.app intervalSimplex (topEdge (A := A) edge)

private theorem top_edge_marked {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) :
    topEdge (A := A) edge ∈ (topMarkedCylinder A).marking :=
  (topMarkedCylinderInr A).preserve (show edge ∈ (max A.toSSet).marking from Set.mem_univ _)

private theorem chosen_edge_marked {A : SSet.Marked.{u}} (edge : A.toSSet _⦋1⦌) :
    chosenEdge (A := A) edge ∈ (pushout (markedCylinderTop A) (upgrade A)).marking :=
  (chart A).hom.preserve (top_edge_marked (A := A) edge)

private theorem top_edge_not_product {n : ℕ} (edge : (Δ[n] : SSet.{u}) _⦋1⦌)
    (distinct : edge 0 ≠ edge 1) :
    topEdge (A := min (Δ[n] : SSet.{u})) edge ∉
      (prod (min (Δ[n] : SSet.{u})) (min (Δ[1] : SSet.{u}))).marking := by
  intro marked
  have h : edge ∈ (min (Δ[n] : SSet.{u})).marking := marked.1
  obtain ⟨vertex, equation⟩ := h
  have h₀ := congrArg (fun e : (Δ[n] : SSet.{u}) _⦋1⦌ => e (0 : Fin 2)) equation
  have h₁ := congrArg (fun e : (Δ[n] : SSet.{u}) _⦋1⦌ => e (1 : Fin 2)) equation
  change vertex (0 : Fin 1) = edge 0 at h₀
  change vertex (0 : Fin 1) = edge 1 at h₁
  exact distinct (h₀.symm.trans h₁)

private abbrev P (A : SSet.Marked.{u}) := pushout (markedCylinderTop A) (upgrade A)

/-- At each of the three levels the specified top edge is marked in the chosen pushout,
    although it is not marked in the original product. -/
example :
    (chosenEdge (A := A1.{u}) carried1 ∈ (P A1.{u}).marking ∧
      topEdge (A := A1.{u}) carried1 ∉ (prod A1.{u} A1.{u}).marking) ∧
    (chosenEdge (A := A2.{u}) carried2 ∈ (P A2.{u}).marking ∧
      topEdge (A := A2.{u}) carried2 ∉ (prod A2.{u} A1.{u}).marking) ∧
    (chosenEdge (A := A3.{u}) carried3 ∈ (P A3.{u}).marking ∧
      topEdge (A := A3.{u}) carried3 ∉ (prod A3.{u} A1.{u}).marking) :=
  ⟨⟨chosen_edge_marked (A := A1.{u}) carried1, top_edge_not_product edge1.{u} (by decide)⟩,
    ⟨chosen_edge_marked (A := A2.{u}) carried2, top_edge_not_product edge2.{u} (by decide)⟩,
    ⟨chosen_edge_marked (A := A3.{u}) carried3, top_edge_not_product edge3.{u} (by decide)⟩⟩

private theorem chosen_edge_map {A B : SSet.Marked.{u}} (f : A ⟶ B)
    (edge : A.toSSet _⦋1⦌) :
    (stockMap f).hom.app intervalSimplex (chosenEdge (A := A) edge) =
      chosenEdge (A := B) (f.hom.app intervalSimplex edge) := by
  have h : topMarkedCylinderInr A ≫ ((chart A).hom ≫ stockMap f) =
      maximalLegMap f ≫ (topMarkedCylinderInr B ≫ (chart B).hom) := by
    rw [whole_map_comparison, ← Category.assoc, ← maximal_leg_naturality, Category.assoc]
  exact congrArg (fun k : max A.toSSet ⟶ P B => k.hom.app intervalSimplex edge) h

private theorem first_step :
    (stockMap middle.{u}).hom.app intervalSimplex (chosenEdge (A := A1.{u}) carried1) =
      chosenEdge (A := A2.{u}) carried2 :=
  (chosen_edge_map middle.{u} carried1).trans
    (congrArg (chosenEdge (A := A2.{u})) middle_edge_value)

private theorem second_step :
    (stockMap finalFace.{u}).hom.app intervalSimplex (chosenEdge (A := A2.{u}) carried2) =
      chosenEdge (A := A3.{u}) carried3 :=
  (chosen_edge_map finalFace.{u} carried2).trans
    (congrArg (chosenEdge (A := A3.{u})) final_edge_value)

/-- The composite sends the very same intermediate marked edge onward, without reselecting it. -/
example : (stockMap middle.{u} ≫ stockMap finalFace.{u}).hom.app intervalSimplex
      (chosenEdge (A := A1.{u}) carried1) = chosenEdge (A := A3.{u}) carried3 := by
  change (stockMap finalFace.{u}).hom.app intervalSimplex
    ((stockMap middle.{u}).hom.app intervalSimplex (chosenEdge (A := A1.{u}) carried1)) = _
  exact (congrArg (fun e => (stockMap finalFace.{u}).hom.app intervalSimplex e) first_step).trans
    second_step

/-- Through the named charts, the whole composite is the landed map of the same composite. -/
example : (chart A1.{u}).hom ≫
      (stockMap middle.{u} ≫ stockMap finalFace.{u}) ≫ (chart A3.{u}).inv =
    topMarkedCylinderMap (middle.{u} ≫ finalFace.{u}) := by
  have finish : (chart A2.{u}).hom ≫ stockMap finalFace.{u} ≫ (chart A3.{u}).inv =
      topMarkedCylinderMap finalFace.{u} := by
    rw [← Category.assoc, whole_map_comparison, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have composition : topMarkedCylinderMap middle.{u} ≫ topMarkedCylinderMap finalFace.{u} =
      topMarkedCylinderMap (middle.{u} ≫ finalFace.{u}) :=
    (topMarkedCylinderFunctor.map_comp middle.{u} finalFace.{u}).symm
  calc
    _ = ((chart A1.{u}).hom ≫ stockMap middle.{u}) ≫
        (stockMap finalFace.{u} ≫ (chart A3.{u}).inv) := by simp only [Category.assoc]
    _ = (topMarkedCylinderMap middle.{u} ≫ (chart A2.{u}).hom) ≫
        (stockMap finalFace.{u} ≫ (chart A3.{u}).inv) := by rw [whole_map_comparison]
    _ = topMarkedCylinderMap middle.{u} ≫ topMarkedCylinderMap finalFace.{u} := by
      rw [Category.assoc, finish]
    _ = topMarkedCylinderMap (middle.{u} ≫ finalFace.{u}) := composition

end MathlibExtTest.TopMarkedCylinderChosenPushout
