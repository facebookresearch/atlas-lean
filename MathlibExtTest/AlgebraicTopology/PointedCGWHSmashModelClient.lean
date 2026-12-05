/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Category.PointedCGWH.CurrentCanonicalSmashSM7

/-!
# Clients of the pointed CGWH smash model structure

The clients keep both original universes `u` and `v`, the actual pointed category
`PointedCGWH = Under CGWH.point`, its native smash product and smash unit `S⁰`, the
opt-in scoped model instances, and the literal free pointed realized boundary and horn
generators `Under.costar CGWH.point`. They read the transferred pointed pushout-product
laws on these literal generators and the original internal-Hom corner maps.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra
open MonoidalCategory
open scoped MonoidalCategory CGWH.modelCategory

universe u v

noncomputable section

example : ModelCategory PointedCGWH.{u, v} := inferInstance

example : IsClosedSymmetricMonoidalModelCategory PointedCGWH.{u, v} := inferInstance

/-- The actual smash unit is cofibrant. -/
example : IsCofibrant (𝟙_ PointedCGWH.{u, v}) :=
  PointedCGWH.modelCategory.smashUnit_isCofibrant

/-- Native pointed classes are created by the underlying CGWH map. -/
example {X Y : PointedCGWH.{u, v}} (f : X ⟶ Y) :
    (Cofibration f ↔ Cofibration f.right) ∧ (Fibration f ↔ Fibration f.right) ∧
      (WeakEquivalence f ↔ WeakEquivalence f.right) :=
  ⟨PointedCGWH.cofibration_iff f, PointedCGWH.fibration_iff f,
    PointedCGWH.weakEquivalence_iff f⟩

/-- The transferred pointed pushout-product laws. -/
theorem pointedCGWH_pushoutProductAxiom : MonoidalPushoutProductAxiom PointedCGWH.{u, v} :=
  IsClosedSymmetricMonoidalModelCategory.toMonoidalPushoutProductAxiom

theorem cgwh_boundary_cofibration' (n : ℕ) :
    cofibrations CGWH.{u, v} (CGWH.realizedBoundaryInclusion.{v, u} n) := by
  rw [← IsWeakFactorizationSystem.llp (W₁ := cofibrations CGWH.{u, v})
    (W₂ := trivialFibrations CGWH.{u, v}), ← CGWH.cofibrantGenerationData.{u, v}.I_rlp]
  exact le_llp_rlp _ _ (CGWH.boundary_mem_realizedBoundaryInclusions n)

theorem cgwh_horn_trivialCofibration' (n : ℕ) (i : Fin (n + 2)) :
    trivialCofibrations CGWH.{u, v} (CGWH.realizedHornInclusion.{v, u} n i) := by
  rw [← IsWeakFactorizationSystem.llp (W₁ := trivialCofibrations CGWH.{u, v})
    (W₂ := fibrations CGWH.{u, v}), ← CGWH.cofibrantGenerationData.{u, v}.J_rlp]
  exact le_llp_rlp _ _ (CGWH.horn_mem_realizedHornInclusions n i)

/-- The literal free pointed realized boundary `(∂Δ[n] ⟶ Δ[n])₊` is a pointed cofibration. -/
theorem pointed_boundary_cofibration (n : ℕ) :
    cofibrations PointedCGWH.{u, v}
      ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedBoundaryInclusion.{v, u} n)) :=
  (Under.costarAdjForget_isQuillenAdjunction CGWH.point.{u, v}).preservesCofibrations _
    (cgwh_boundary_cofibration' n)

/-- The literal free pointed realized horn `(Λ[n+1, i] ⟶ Δ[n+1])₊` is a pointed generating
trivial cofibration. -/
theorem pointed_horn_trivialCofibration (n : ℕ) (i : Fin (n + 2)) :
    trivialCofibrations PointedCGWH.{u, v}
      ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedHornInclusion.{v, u} n i)) :=
  (Under.costarAdjForget_isQuillenAdjunction CGWH.point.{u, v}).preservesTrivialCofibrations _
    (cgwh_horn_trivialCofibration' n i)

/-- Smash pushout-product of two literal free pointed boundaries is a pointed cofibration. -/
example (n m : ℕ) :
    cofibrations PointedCGWH.{u, v}
      ((Arrow.mk ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedBoundaryInclusion.{v, u} n)) □
        Arrow.mk ((Under.costar CGWH.point.{u, v}).map
          (CGWH.realizedBoundaryInclusion.{v, u} m))).hom) :=
  pointedCGWH_pushoutProductAxiom.cofibration_pushoutProduct _ _
    (pointed_boundary_cofibration n) (pointed_boundary_cofibration m)

/-- Smash pushout-product of a literal free pointed horn with a literal free pointed boundary
is a pointed trivial cofibration. -/
example (n m : ℕ) (i : Fin (n + 2)) :
    trivialCofibrations PointedCGWH.{u, v}
      ((Arrow.mk ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedHornInclusion.{v, u} n i)) □
        Arrow.mk ((Under.costar CGWH.point.{u, v}).map
          (CGWH.realizedBoundaryInclusion.{v, u} m))).hom) :=
  pointedCGWH_pushoutProductAxiom.trivial_pushoutProduct_left _ _
    (pointed_horn_trivialCofibration n i) (pointed_boundary_cofibration m)

/-- Smash pushout-product of a literal free pointed boundary with a literal free pointed horn
is a pointed trivial cofibration. -/
example (n m : ℕ) (i : Fin (m + 2)) :
    trivialCofibrations PointedCGWH.{u, v}
      ((Arrow.mk ((Under.costar CGWH.point.{u, v}).map
          (CGWH.realizedBoundaryInclusion.{v, u} n)) □
        Arrow.mk ((Under.costar CGWH.point.{u, v}).map
          (CGWH.realizedHornInclusion.{v, u} m i))).hom) :=
  pointedCGWH_pushoutProductAxiom.trivial_pushoutProduct_right _ _
    (pointed_boundary_cofibration n) (pointed_horn_trivialCofibration m i)

/-- The original internal-Hom corner of a literal pointed generating trivial cofibration
against a pointed fibration is a pointed trivial fibration. -/
example (n : ℕ) (i : Fin (n + 2)) {X Y : PointedCGWH.{u, v}} (p : X ⟶ Y)
    (hp : fibrations PointedCGWH.{u, v} p)
    (pb : MonoidalClosed.internalHom.PullbackObjObj
      ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedHornInclusion.{v, u} n i)) p) :
    trivialFibrations PointedCGWH.{u, v} pb.π :=
  PointedCGWH.CurrentCanonicalSmashSM7.trivial_left _ p
    (pointed_horn_trivialCofibration n i) hp pb

/-- The original internal-Hom corner of a literal pointed boundary against a pointed fibration
is a pointed fibration. -/
example (n : ℕ) {X Y : PointedCGWH.{u, v}} (p : X ⟶ Y)
    (hp : fibrations PointedCGWH.{u, v} p)
    (pb : MonoidalClosed.internalHom.PullbackObjObj
      ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedBoundaryInclusion.{v, u} n)) p) :
    fibrations PointedCGWH.{u, v} pb.π :=
  PointedCGWH.CurrentCanonicalSmashSM7.fibration _ p (pointed_boundary_cofibration n) hp pb

/-- The pointed unit axiom is inhabited. -/
example : Nonempty (MonoidalUnitAxiomWitness PointedCGWH.{u, v}) :=
  IsClosedSymmetricMonoidalModelCategory.unit_axiom

end
