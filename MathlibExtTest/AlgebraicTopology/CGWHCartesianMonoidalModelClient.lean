/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CGWHCartesianMonoidalModel

/-!
# Clients of the cartesian monoidal model structure on CGWH

The clients keep both original universes `u` and `v`, the opt-in scoped model and braiding
instances, the literal internal realized boundary and horn inclusions, and the cartesian
pushout-product `□`. They read Hovey's pushout-product and unit axioms on the native classes
and specialize them to the original generating boundary and horn maps.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra MonoidalCategory
open scoped MonoidalCategory CGWH.modelCategory

universe u v

noncomputable section

example : IsClosedSymmetricMonoidalModelCategory CGWH.{u, v} := inferInstance

example : IsCofibrant (𝟙_ CGWH.{u, v}) := CGWH.modelCategory.tensorUnit_isCofibrant

/-- The pushout-product laws of the selected cartesian model instance. -/
theorem cgwh_pushoutProductAxiom : MonoidalPushoutProductAxiom CGWH.{u, v} :=
  IsClosedSymmetricMonoidalModelCategory.toMonoidalPushoutProductAxiom

/-- The selected native pushout-product laws. -/
example : PushoutProductLe (cofibrations CGWH.{u, v}) (cofibrations CGWH.{u, v})
      (cofibrations CGWH.{u, v}) ∧
    PushoutProductLe (trivialCofibrations CGWH.{u, v}) (cofibrations CGWH.{u, v})
      (trivialCofibrations CGWH.{u, v}) ∧
    PushoutProductLe (cofibrations CGWH.{u, v}) (trivialCofibrations CGWH.{u, v})
      (trivialCofibrations CGWH.{u, v}) :=
  ⟨cgwh_pushoutProductAxiom.cofibration_pushoutProduct,
    cgwh_pushoutProductAxiom.trivial_pushoutProduct_left,
    cgwh_pushoutProductAxiom.trivial_pushoutProduct_right⟩

/-- Native trivial fibrations are the right class of the literal realized boundaries. -/
theorem cgwh_trivialFibrations_eq : trivialFibrations CGWH.{u, v} =
    CGWH.realizedBoundaryInclusions.{u, v}.rlp :=
  (CGWH.cofibrantGenerationData.{u, v}.I_rlp).symm

/-- Native fibrations are the right class of the literal realized horns. -/
theorem cgwh_fibrations_eq : fibrations CGWH.{u, v} =
    CGWH.realizedHornInclusions.{u, v}.rlp :=
  (CGWH.cofibrantGenerationData.{u, v}.J_rlp).symm

theorem cgwh_boundary_cofibration (n : ℕ) :
    cofibrations CGWH.{u, v} (CGWH.realizedBoundaryInclusion.{v, u} n) := by
  rw [← IsWeakFactorizationSystem.llp (W₁ := cofibrations CGWH.{u, v})
    (W₂ := trivialFibrations CGWH.{u, v}), cgwh_trivialFibrations_eq]
  exact le_llp_rlp _ _ (CGWH.boundary_mem_realizedBoundaryInclusions n)

theorem cgwh_horn_trivialCofibration (n : ℕ) (i : Fin (n + 2)) :
    trivialCofibrations CGWH.{u, v} (CGWH.realizedHornInclusion.{v, u} n i) := by
  rw [← IsWeakFactorizationSystem.llp (W₁ := trivialCofibrations CGWH.{u, v})
    (W₂ := fibrations CGWH.{u, v}), cgwh_fibrations_eq]
  exact le_llp_rlp _ _ (CGWH.horn_mem_realizedHornInclusions n i)

/-- The pushout-product of two literal realized boundary inclusions is a native cofibration. -/
example (n m : ℕ) :
    Cofibration ((Arrow.mk (CGWH.realizedBoundaryInclusion.{v, u} n) □
      Arrow.mk (CGWH.realizedBoundaryInclusion.{v, u} m)).hom) := by
  rw [cofibration_iff]
  exact cgwh_pushoutProductAxiom.cofibration_pushoutProduct _ _
    (cgwh_boundary_cofibration n) (cgwh_boundary_cofibration m)

/-- A literal realized horn `□` a literal realized boundary is a native trivial cofibration. -/
example (n m : ℕ) (i : Fin (n + 2)) :
    Cofibration ((Arrow.mk (CGWH.realizedHornInclusion.{v, u} n i) □
        Arrow.mk (CGWH.realizedBoundaryInclusion.{v, u} m)).hom) ∧
      WeakEquivalence ((Arrow.mk (CGWH.realizedHornInclusion.{v, u} n i) □
        Arrow.mk (CGWH.realizedBoundaryInclusion.{v, u} m)).hom) := by
  rw [← mem_trivialCofibrations_iff]
  exact cgwh_pushoutProductAxiom.trivial_pushoutProduct_left _ _
    (cgwh_horn_trivialCofibration n i) (cgwh_boundary_cofibration m)

/-- A literal realized boundary `□` a literal realized horn is a native trivial cofibration. -/
example (n m : ℕ) (i : Fin (m + 2)) :
    Cofibration ((Arrow.mk (CGWH.realizedBoundaryInclusion.{v, u} n) □
        Arrow.mk (CGWH.realizedHornInclusion.{v, u} m i)).hom) ∧
      WeakEquivalence ((Arrow.mk (CGWH.realizedBoundaryInclusion.{v, u} n) □
        Arrow.mk (CGWH.realizedHornInclusion.{v, u} m i)).hom) := by
  rw [← mem_trivialCofibrations_iff]
  exact cgwh_pushoutProductAxiom.trivial_pushoutProduct_right _ _
    (cgwh_boundary_cofibration n) (cgwh_horn_trivialCofibration m i)

/-- A boundary-horn pushout-product lifts against every native fibration. -/
example (n m : ℕ) (i : Fin (m + 2)) {X Y : CGWH.{u, v}} (p : X ⟶ Y) [Fibration p] :
    HasLiftingProperty ((Arrow.mk (CGWH.realizedBoundaryInclusion.{v, u} n) □
      Arrow.mk (CGWH.realizedHornInclusion.{v, u} m i)).hom) p := by
  have h := cgwh_pushoutProductAxiom.trivial_pushoutProduct_right _ _
    (cgwh_boundary_cofibration.{u, v} n) (cgwh_horn_trivialCofibration.{u, v} m i)
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).1 h
  infer_instance

/-- The unit axiom is inhabited. -/
example : Nonempty (MonoidalUnitAxiomWitness CGWH.{u, v}) :=
  IsClosedSymmetricMonoidalModelCategory.unit_axiom

end
