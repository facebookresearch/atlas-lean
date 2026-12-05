/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CompactlyGeneratedModelStructure

/-!
# Clients of the boundary-generated model structure on compactly generated spaces

The clients keep both original universes `u` and `v`, the original generator
cardinal `realizedGeneratorCardinal.{v}`, the literal internal boundary and horn
inclusions, and the opt-in model instance `CompactlyGenerated.modelCategory`.
They read the native cofibration, fibration and weak-equivalence classes and
both native factorizations of an arbitrary map.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra
open scoped CompactlyGenerated.modelCategory

universe u v

noncomputable section

example : ModelCategory CompactlyGenerated.{u, v} := inferInstance

/-- Native cofibrations are the boundary-generated left class. -/
example {X Y : CompactlyGenerated.{u, v}} (f : X ⟶ Y) :
    Cofibration f ↔ CompactlyGenerated.realizedBoundaryInclusions.{u, v}.rlp.llp f := by
  rw [cofibration_iff, CompactlyGenerated.realizedBoundaryInclusions_rlp_llp]
  rfl

/-- Native fibrations are the horn right class. -/
example {X Y : CompactlyGenerated.{u, v}} (f : X ⟶ Y) :
    Fibration f ↔ CompactlyGenerated.realizedHornInclusions.{u, v}.rlp f := by
  rw [fibration_iff, CompactlyGenerated.realizedHornInclusions_rlp]
  rfl

/-- Native weak equivalences are created by the inclusion into `TopCat`. -/
example {X Y : CompactlyGenerated.{u, v}} (f : X ⟶ Y) :
    WeakEquivalence f ↔
      TopCat.weakHomotopyEquivalences.{v}
        (CompactlyGenerated.compactlyGeneratedToTop.{u, v}.map f) := by
  rw [weakEquivalence_iff]
  rfl

theorem compactlyGenerated_trivialFibrations_eq : trivialFibrations CompactlyGenerated.{u, v} =
    CompactlyGenerated.realizedBoundaryInclusions.{u, v}.rlp :=
  (CompactlyGenerated.cofibrantGenerationData.{u, v}.I_rlp).symm

theorem compactlyGenerated_fibrations_eq : fibrations CompactlyGenerated.{u, v} =
    CompactlyGenerated.realizedHornInclusions.{u, v}.rlp :=
  (CompactlyGenerated.cofibrantGenerationData.{u, v}.J_rlp).symm

/-- Native trivial cofibrations are the horn left class. -/
theorem compactlyGenerated_trivialCofibrations_eq : trivialCofibrations CompactlyGenerated.{u, v} =
    CompactlyGenerated.realizedHornInclusions.{u, v}.rlp.llp := by
  rw [← compactlyGenerated_fibrations_eq]
  exact (IsWeakFactorizationSystem.llp (W₁ := trivialCofibrations CompactlyGenerated.{u, v})
    (W₂ := fibrations CompactlyGenerated.{u, v})).symm

/-- The literal internal boundary inclusions are native cofibrations. -/
example (n : ℕ) : Cofibration (CompactlyGenerated.realizedBoundaryInclusion.{v, u} n) := by
  rw [cofibration_iff, ← IsWeakFactorizationSystem.llp
    (W₁ := cofibrations CompactlyGenerated.{u, v})
    (W₂ := trivialFibrations CompactlyGenerated.{u, v}), compactlyGenerated_trivialFibrations_eq]
  exact le_llp_rlp _ _ (CompactlyGenerated.boundary_mem_realizedBoundaryInclusions n)

/-- The literal internal horn inclusions are native trivial cofibrations. -/
example (n : ℕ) (i : Fin (n + 2)) :
    Cofibration (CompactlyGenerated.realizedHornInclusion.{v, u} n i) ∧
      WeakEquivalence (CompactlyGenerated.realizedHornInclusion.{v, u} n i) := by
  rw [← mem_trivialCofibrations_iff, compactlyGenerated_trivialCofibrations_eq]
  exact le_llp_rlp _ _ (CompactlyGenerated.horn_mem_realizedHornInclusions n i)

/-- Both native factorizations of an arbitrary map. -/
example {X Y : CompactlyGenerated.{u, v}} (f : X ⟶ Y) :
    (∃ (Z : CompactlyGenerated.{u, v}) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      Cofibration i ∧ WeakEquivalence i ∧ Fibration p) ∧
    (∃ (Z : CompactlyGenerated.{u, v}) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      Cofibration i ∧ Fibration p ∧ WeakEquivalence p) := by
  refine ⟨?_, ?_⟩
  · let d := factorizationData (trivialCofibrations CompactlyGenerated.{u, v})
      (fibrations CompactlyGenerated.{u, v}) f
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff d.i).1 d.hi
    exact ⟨d.Z, d.i, d.p, d.fac, hc, hw, (fibration_iff d.p).2 d.hp⟩
  · let d := factorizationData (cofibrations CompactlyGenerated.{u, v})
      (trivialFibrations CompactlyGenerated.{u, v}) f
    obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff d.p).1 d.hp
    exact ⟨d.Z, d.i, d.p, d.fac, (cofibration_iff d.i).2 d.hi, hf, hw⟩

/-- Native lifting of a trivial cofibration against a fibration. -/
example {A B X Y : CompactlyGenerated.{u, v}} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [WeakEquivalence i] [Fibration p] : HasLiftingProperty i p :=
  inferInstance

/-- The fixed-cardinal generation data retains the literal generating families. -/
example : (CompactlyGenerated.cofibrantGenerationData.{u, v}).I =
      CompactlyGenerated.realizedBoundaryInclusions.{u, v} ∧
    (CompactlyGenerated.cofibrantGenerationData.{u, v}).J =
      CompactlyGenerated.realizedHornInclusions.{u, v} :=
  ⟨rfl, rfl⟩

end
