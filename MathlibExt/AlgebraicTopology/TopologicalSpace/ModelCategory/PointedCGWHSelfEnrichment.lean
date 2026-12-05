/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ClosedSelfEnrichment
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions
public import MathlibExt.Topology.Category.PointedCGWH.CurrentCanonicalSmashSM7

/-!
# Tensor and cotensor data of the self-enriched pointed CGWH model

For `PointedCGWH = Under CGWH.point` with its native smash product, based internal Hom and
Mathlib's scoped closed self-enrichment, the literal tensor functors are `tensorLeft X` with
the smash/based-Hom adjunction, and the literal dual cotensor functors send `M` to the opposite
of the based mapping object into `Y`, with the swap adjunction. Tensoring with a cofibrant pointed
space preserves cofibrations, and precomposition by a cofibration into a pointed space is a
fibration, from the transferred smash pushout-product laws. These are exactly the pointset data
consumed by the chosen enriched-Hom localization.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory MonoidalCategory HomotopicalAlgebra
open scoped MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

/-- The transferred smash pushout-product laws of pointed CGWH spaces. -/
theorem smashPushoutProductAxiom : MonoidalPushoutProductAxiom PointedCGWH.{u, v} :=
  IsClosedSymmetricMonoidalModelCategory.toMonoidalPushoutProductAxiom

/-- The literal tensor and cotensor adjunction data of the pointed CGWH self-enrichment. -/
def selfPointsetData :
    EnrichedHomClassesFromAdjunctions.PointsetData (V := PointedCGWH.{u, v})
      (C := PointedCGWH.{u, v}) where
  tensor X := tensorLeft X
  tensorAdj X := ClosedSelfEnrichment.tensorAdjunction X
  cotensor Y := ClosedSelfEnrichment.cotensor Y
  cotensorAdj Y := ClosedSelfEnrichment.cotensorAdjunction Y
  tensorCof X _ _ _ i hi := ClosedSelfEnrichment.tensor_cofibration smashPushoutProductAxiom X i hi
  cotensorCof Y _ _ _ i hi := ClosedSelfEnrichment.pre_fibration smashPushoutProductAxiom i hi Y

/-- The two Hom class conditions of the pointed CGWH self-enrichment. -/
theorem selfHomClassCompatibility :
    ChosenEnrichedHomLocalization.HomClassCompatibility (V := PointedCGWH.{u, v})
      (C := PointedCGWH.{u, v}) :=
  EnrichedHomClassesFromAdjunctions.compatibility selfPointsetData

end PointedCGWH
