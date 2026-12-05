/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHSelfEnrichment
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHReplacements
import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceProjection
import MathlibExt.AlgebraicTopology.ModelCategory.ChosenDerivedEnrichedComposition

/-!
# Clients of the pointed CGWH self-enrichment data

The clients keep the actual `PointedCGWH = Under CGWH.point`, its native smash product and
based internal Hom, Mathlib's scoped closed self-enrichment, the transferred smash SM7 instance
and the actual replacements `PointedCGWH.cofibrantReplacement` and
`PointedCGWH.fibrantReplacement`. They read the literal tensor/cotensor data, the SM7 corner on
literal free pointed generators, and the derived self-enrichment of the pointed homotopy
category with its literal identity and composition.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

universe u v

noncomputable section

namespace PointedCGWHSelfEnrichmentClient

/-- The literal tensor functor is left tensoring with the native smash product. -/
example (X : PointedCGWH.{u, v}) : PointedCGWH.selfPointsetData.tensor X = tensorLeft X :=
  rfl

/-- The literal cotensor functor is the opposite based mapping object into `Y`. -/
example (Y M : PointedCGWH.{u, v}) :
    (PointedCGWH.selfPointsetData.cotensor Y).obj M = op ((ihom M).obj Y) :=
  rfl

/-- The self-enriched Hom object is the based internal Hom. -/
example (X Y : PointedCGWH.{u, v}) :
    (EnrichedCategory.Hom X Y : PointedCGWH.{u, v}) = (ihom X).obj Y :=
  rfl

theorem pointed_boundary_cofibration (n : ℕ) :
    cofibrations PointedCGWH.{u, v}
      ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedBoundaryInclusion.{v, u} n)) := by
  apply (Under.costarAdjForget_isQuillenAdjunction CGWH.point.{u, v}).preservesCofibrations
  rw [← IsWeakFactorizationSystem.llp (W₁ := cofibrations CGWH.{u, v})
    (W₂ := trivialFibrations CGWH.{u, v}), ← CGWH.cofibrantGenerationData.{u, v}.I_rlp]
  exact le_llp_rlp _ _ (CGWH.boundary_mem_realizedBoundaryInclusions n)

/-- The cotensor cofibration condition on a literal free pointed boundary is the SM7 corner:
precomposition of based mapping objects into any pointed space is a fibration. -/
example (n : ℕ) (Y : PointedCGWH.{u, v}) :
    fibrations PointedCGWH.{u, v}
      ((MonoidalClosed.pre
        ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedBoundaryInclusion.{v, u} n))).app Y) :=
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  PointedCGWH.selfPointsetData.cotensorCof Y _ (pointed_boundary_cofibration n)

/-- Tensoring with the cofibrant unit `S⁰` preserves the literal free pointed boundary. -/
example (n : ℕ) :
    cofibrations PointedCGWH.{u, v}
      (𝟙_ PointedCGWH.{u, v} ◁
        (Under.costar CGWH.point.{u, v}).map (CGWH.realizedBoundaryInclusion.{v, u} n)) :=
  let _ : IsCofibrant (𝟙_ PointedCGWH.{u, v}) := PointedCGWH.modelCategory.smashUnit_isCofibrant
  PointedCGWH.selfPointsetData.tensorCof _ _ (pointed_boundary_cofibration n)

local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)

/-- The derived smash product of the pointed homotopy category. -/
@[instance_reducible]
def derivedSmash : MonoidalCategory (Ho) :=
  DerivedTensorSource.MonoidalHo.monoidalCategory PointedCGWH.cofibrantReplacement.{u, v}

/-- The lax monoidal projection for the derived smash product. -/
@[instance_reducible]
def projectionLax : letI := derivedSmash.{u, v}; (π).LaxMonoidal :=
  DerivedTensorSource.MonoidalHo.projectionLaxMonoidal PointedCGWH.cofibrantReplacement.{u, v}

/-- The derived self-enrichment of the pointed homotopy category over its derived smash product,
from the literal self-enrichment data and the actual replacements. -/
@[instance_reducible]
def derivedSelfEnrichment : letI := derivedSmash.{u, v}; EnrichedCategory (Ho) (Ho) := by
  letI := derivedSmash.{u, v}
  letI := projectionLax.{u, v}
  exact ChosenDerivedEnrichedComposition.enrichment PointedCGWH.cofibrantReplacement.{u, v}
    PointedCGWH.fibrantReplacement.{u, v} PointedCGWH.selfHomClassCompatibility

/-- Its identity is the projected original self-enriched identity. -/
example (X : Ho) :
    letI := derivedSmash.{u, v}
    letI := projectionLax.{u, v}
    @eId (Ho) _ _ (Ho) derivedSelfEnrichment.{u, v} X =
      Functor.LaxMonoidal.ε (π) ≫
        (π).map (eId PointedCGWH.{u, v}
          ((BifibrantEnrichedHomComparison.bifibrant PointedCGWH.cofibrantReplacement
            PointedCGWH.fibrantReplacement).obj
              (ChosenDerivedEnrichedComposition.sourceObject X))) ≫
          (ChosenDerivedEnrichedComposition.homIso PointedCGWH.cofibrantReplacement
            PointedCGWH.fibrantReplacement PointedCGWH.selfHomClassCompatibility X X).inv := by
  let := derivedSmash.{u, v}
  let := projectionLax.{u, v}
  exact ChosenDerivedEnrichedComposition.identity_formula _ _ _ X

/-- Its composition is the projected original self-enriched composition. -/
example (X Y Z : Ho) :
    letI := derivedSmash.{u, v}
    letI := projectionLax.{u, v}
    @eComp (Ho) _ _ (Ho) derivedSelfEnrichment.{u, v} X Y Z =
      ((ChosenDerivedEnrichedComposition.homIso PointedCGWH.cofibrantReplacement
            PointedCGWH.fibrantReplacement PointedCGWH.selfHomClassCompatibility X Y).hom ⊗ₘ
          (ChosenDerivedEnrichedComposition.homIso PointedCGWH.cofibrantReplacement
            PointedCGWH.fibrantReplacement PointedCGWH.selfHomClassCompatibility Y Z).hom) ≫
        Functor.LaxMonoidal.μ (π) _ _ ≫
          (π).map (eComp PointedCGWH.{u, v}
            ((BifibrantEnrichedHomComparison.bifibrant PointedCGWH.cofibrantReplacement
              PointedCGWH.fibrantReplacement).obj
                (ChosenDerivedEnrichedComposition.sourceObject X))
            ((BifibrantEnrichedHomComparison.bifibrant PointedCGWH.cofibrantReplacement
              PointedCGWH.fibrantReplacement).obj
                (ChosenDerivedEnrichedComposition.sourceObject Y))
            ((BifibrantEnrichedHomComparison.bifibrant PointedCGWH.cofibrantReplacement
              PointedCGWH.fibrantReplacement).obj
                (ChosenDerivedEnrichedComposition.sourceObject Z))) ≫
            (ChosenDerivedEnrichedComposition.homIso PointedCGWH.cofibrantReplacement
              PointedCGWH.fibrantReplacement PointedCGWH.selfHomClassCompatibility X Z).inv := by
  let := derivedSmash.{u, v}
  let := projectionLax.{u, v}
  exact ChosenDerivedEnrichedComposition.composition_formula _ _ _ X Y Z

end PointedCGWHSelfEnrichmentClient

end
