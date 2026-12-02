/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentFullBoundaryNegativeMaps
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHornShortLegs

/-!
# Composition-face maps from a boundary simplex

A coherent-nerve boundary simplex contains both endpoint faces. They determine the left and
right interval Hom maps for every interior vertex and hence a map on its positive composition
face. Restricting to any inner horn preserves these maps.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.BoundaryHomFaces
open SimplicialEnrichment HornBoxFaces

variable {C : Carrier.{u}} {n : ℕ}
  (f : (∂Δ[n + 2] : SSet.{u}) ⟶ coherentNerveFunctor.obj C)

/-- The interior face index 1 in Fin (n + 3). -/
def canonicalIndex : Fin (n + 3) := 1

/-- The canonical interior face index differs from 0. -/
theorem canonicalIndex_ne_zero : canonicalIndex (n := n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 1 = 0 at hv
  omega

/-- The canonical interior face index differs from the last vertex. -/
theorem canonicalIndex_ne_last : canonicalIndex (n := n) ≠ Fin.last (n + 2) := by
  intro h
  have hv := congrArg Fin.val h
  change 1 = n + 2 at hv
  omega

/-- The boundary Hom map from the first vertex to the interior vertex b. -/
def leftMap (b : Interior.{u} n) :
    nerve (SimplicialThickening.Path (ULift.up.{u} (0 : Fin (n + 3))) b.val) ⟶
      (BoundaryFaces.object f 0 ⟶[SSet.{u}] BoundaryFaces.object f (HornBoxFaces.vertex b)) :=
  HornBoxFaces.leftMap (BoundaryFaces.horn f canonicalIndex)
    canonicalIndex_ne_zero canonicalIndex_ne_last b

/-- The boundary Hom map from b to the last vertex. -/
def rightMap (b : Interior.{u} n) :
    nerve (SimplicialThickening.Path b.val (ULift.up.{u} (Fin.last (n + 2)))) ⟶
      (BoundaryFaces.object f (HornBoxFaces.vertex b) ⟶[SSet.{u}] BoundaryFaces.object f
        (Fin.last (n + 2))) :=
  HornBoxFaces.rightMap (BoundaryFaces.horn f canonicalIndex)
    canonicalIndex_ne_zero canonicalIndex_ne_last b

/-- Restricting the boundary to an inner horn preserves its left interval Hom map. -/
theorem leftMap_horn (i : Fin (n + 3)) (hi₀ : i ≠ 0) (hiₙ : i ≠ Fin.last (n + 2))
    (b : Interior.{u} n) :
    HornBoxFaces.leftMap (BoundaryFaces.horn f i) hi₀ hiₙ b = leftMap f b := by
  rw [HornShortLegs.leftMap_eq_lastFace]
  unfold leftMap
  rw [HornShortLegs.leftMap_eq_lastFace]
  rfl

/-- Restricting the boundary to an inner horn preserves its right interval Hom map. -/
theorem rightMap_horn (i : Fin (n + 3)) (hi₀ : i ≠ 0) (hiₙ : i ≠ Fin.last (n + 2))
    (b : Interior.{u} n) :
    HornBoxFaces.rightMap (BoundaryFaces.horn f i) hi₀ hiₙ b = rightMap f b := by
  rw [HornShortLegs.rightMap_eq_firstFace]
  unfold rightMap
  rw [HornShortLegs.rightMap_eq_firstFace]
  rfl

/-- Compose the two boundary interval Hom maps through the positive-face product chart. -/
def positiveMap (b : Interior.{u} n) :
    (CompositionFace.positive (ULift.up 0) b.val (ULift.up (Fin.last (n + 2))) : SSet.{u}) ⟶
      (BoundaryFaces.object f 0 ⟶[SSet.{u}] BoundaryFaces.object f (Fin.last (n + 2))) :=
  (CompositionFace.positiveIso (ULift.up 0) b.val (ULift.up (Fin.last (n + 2)))).inv ≫
    (leftMap f b ⊗ₘ rightMap f b) ≫
      eComp SSet.{u} (BoundaryFaces.object f 0) (BoundaryFaces.object f (HornBoxFaces.vertex b))
        (BoundaryFaces.object f (Fin.last (n + 2)))

/-- Restricting the boundary to an inner horn preserves its positive-face Hom map. -/
theorem positiveMap_horn (i : Fin (n + 3)) (hi₀ : i ≠ 0) (hiₙ : i ≠ Fin.last (n + 2))
    (b : Interior.{u} n) :
    HornBoxFaces.positiveMap (BoundaryFaces.horn f i) hi₀ hiₙ b = positiveMap f b := by
  unfold HornBoxFaces.positiveMap positiveMap
  rw [leftMap_horn, rightMap_horn]
  rfl

end CategoryTheory.CoherentRealization.BoundaryHomFaces
