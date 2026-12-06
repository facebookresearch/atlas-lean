/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.TopMarkedCylinder
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Separation of the chosen cylinder's endpoint sections

At the same coefficient vertex, the two sections read back the two different
boundary vertices of the interval under the second projection of the chart.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial

universe u

namespace MathlibExtTest.TopMarkedCylinderChosenEndpointSeparation

open SSet.Marked

private abbrev U := SSet.Marked.forget.{u}

private abbrev simplex : SSet.{u} := Δ[1]
private abbrev markedSimplex := min simplex.{u}
private abbrev topLeg := markedCylinderTop markedSimplex.{u}
private abbrev upgrade : markedSimplex.{u} ⟶ max markedSimplex.{u}.toSSet :=
  toMax (𝟙 markedSimplex.{u}.toSSet)

private theorem cylinderSquare :
    IsPushout topLeg.{u} upgrade.{u} (topMarkedCylinderInl markedSimplex.{u})
      (topMarkedCylinderInr markedSimplex.{u}) :=
  IsPushout.of_isColimit (topMarkedCylinderIsColimit markedSimplex.{u})

local instance : HasPushout topLeg.{u} upgrade.{u} := cylinderSquare.{u}.hasPushout

private abbrev chosen := pushout topLeg.{u} upgrade.{u}

private def chart : simplex.{u} ⊗ simplex.{u} ≅ U.{u}.obj chosen.{u} :=
  U.{u}.mapIso (cylinderSquare.{u}.isoPushout)

private def bottom : simplex.{u} ⟶ U.{u}.obj chosen.{u} :=
  U.{u}.map (markedCylinderBottom markedSimplex.{u} ≫ pushout.inl topLeg.{u} upgrade.{u})

private def top : simplex.{u} ⟶ U.{u}.obj chosen.{u} :=
  U.{u}.map (pushout.inr topLeg.{u} upgrade.{u})

private def readTime : U.{u}.obj chosen.{u} ⟶ simplex.{u} :=
  chart.{u}.inv ≫ snd simplex.{u} simplex.{u}

private def boundaryVertex (face : Fin 2) : (Δ[0] : SSet.{u}) ⟶ simplex.{u} :=
  SSet.boundary.ι face ≫ (SSet.boundary.{u} 1).ι

/-- The same vertex separates the actual bottom and maximal-arm sections. -/
private theorem same_vertex_separation :
    (boundaryVertex.{u} 1 ≫ bottom.{u} ≫ readTime.{u} = boundaryVertex.{u} 1) ∧
    (boundaryVertex.{u} 1 ≫ top.{u} ≫ readTime.{u} = boundaryVertex.{u} 0) ∧
    bottom.{u} ≠ top.{u} := by
  have productLeg : pushout.inl topLeg.{u} upgrade.{u} ≫ cylinderSquare.{u}.isoPushout.inv =
      topMarkedCylinderInl markedSimplex.{u} :=
    cylinderSquare.{u}.inl_isoPushout_inv
  have maximalLeg : pushout.inr topLeg.{u} upgrade.{u} ≫ cylinderSquare.{u}.isoPushout.inv =
      topMarkedCylinderInr markedSimplex.{u} :=
    cylinderSquare.{u}.inr_isoPushout_inv
  have bottomInv : bottom.{u} ≫ chart.{u}.inv = SSet.ι₀ := by
    change U.{u}.map (markedCylinderBottom markedSimplex.{u} ≫
        pushout.inl topLeg.{u} upgrade.{u}) ≫
        U.{u}.map (cylinderSquare.{u}.isoPushout.inv) =
      U.{u}.map (markedCylinderBottom markedSimplex.{u})
    rw [← Functor.map_comp, Category.assoc, productLeg]
    change (SSet.ι₀ : simplex.{u} ⟶ simplex.{u} ⊗ simplex.{u}) ≫
      𝟙 (simplex.{u} ⊗ simplex.{u}) = SSet.ι₀
    exact Category.comp_id _
  have topInv : top.{u} ≫ chart.{u}.inv = SSet.ι₁ := by
    change U.{u}.map (pushout.inr topLeg.{u} upgrade.{u}) ≫
        U.{u}.map (cylinderSquare.{u}.isoPushout.inv) =
      U.{u}.map (topMarkedCylinderInr markedSimplex.{u})
    rw [← Functor.map_comp, maximalLeg]
  have bottomRead : boundaryVertex.{u} 1 ≫ bottom.{u} ≫ readTime.{u} = boundaryVertex.{u} 1 := by
    rw [readTime, ← Category.assoc bottom.{u}, bottomInv, SSet.ι₀_snd, SSet.comp_const,
      boundaryVertex, SSet.boundary.ι_ι, SSet.stdSimplex.δ_one_eq_const]
  have topRead : boundaryVertex.{u} 1 ≫ top.{u} ≫ readTime.{u} = boundaryVertex.{u} 0 := by
    rw [readTime, ← Category.assoc top.{u}, topInv, SSet.ι₁_snd, SSet.comp_const,
      boundaryVertex, SSet.boundary.ι_ι, SSet.stdSimplex.δ_zero_eq_const]
  refine ⟨bottomRead, topRead, ?_⟩
  intro equalSections
  have equalRead := congrArg (fun sectionMap : simplex.{u} ⟶ U.{u}.obj chosen.{u} =>
    boundaryVertex.{u} 1 ≫ sectionMap ≫ readTime.{u}) equalSections
  have equalVertices := bottomRead.symm.trans (equalRead.trans topRead)
  have equalBoundaryCofaces :
      SSet.stdSimplex.{u}.δ (1 : Fin 2) = SSet.stdSimplex.{u}.δ (0 : Fin 2) := by
    simpa only [boundaryVertex, SSet.boundary.ι_ι] using equalVertices
  change SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2)) =
    SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2)) at equalBoundaryCofaces
  have equalCofaces := SSet.stdSimplex.{u}.map_injective equalBoundaryCofaces
  have equalLabels := congrArg (fun face : ⦋0⦌ ⟶ ⦋1⦌ => face.toOrderHom (0 : Fin 1)) equalCofaces
  change (0 : Fin 2) = 1 at equalLabels
  exact (by decide : (0 : Fin 2) ≠ 1) equalLabels

/-- The actual chosen endpoint sections and their common second-coordinate projection. -/
structure EndpointFixture where
  /-- The forgotten carrier of the chosen pushout. -/
  carrier : SSet.{u}
  /-- The section through the original bottom and product injection. -/
  bottomSection : (Δ[1] : SSet.{u}) ⟶ carrier
  /-- The section through the original maximal-arm injection. -/
  topSection : (Δ[1] : SSet.{u}) ⟶ carrier
  /-- The original inverse chart followed by the interval projection. -/
  timeProjection : carrier ⟶ (Δ[1] : SSet.{u})
  /-- The bottom section sends vertex zero to interval vertex zero. -/
  bottomReadback : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ bottomSection ≫ timeProjection =
    SSet.stdSimplex.{u}.δ (1 : Fin 2)
  /-- The top section at that same input sends it to interval vertex one. -/
  topReadback : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ topSection ≫ timeProjection =
    SSet.stdSimplex.{u}.δ (0 : Fin 2)

/-- The sections and projection of the chosen marked cylinder on the minimally marked edge. -/
def endpointFixture : EndpointFixture.{u} where
  carrier := U.{u}.obj chosen.{u}
  bottomSection := bottom.{u}
  topSection := top.{u}
  timeProjection := readTime.{u}
  bottomReadback := by
    simpa only [boundaryVertex, SSet.boundary.ι_ι] using same_vertex_separation.{u}.1
  topReadback := by
    simpa only [boundaryVertex, SSet.boundary.ι_ι] using same_vertex_separation.{u}.2.1

end MathlibExtTest.TopMarkedCylinderChosenEndpointSeparation
