/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CGWHGeneratorRealizationLifting
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CGWHPointCofibrant

/-! Clients of the chosen CGWH model and its literal realized generators. -/

open CategoryTheory MorphismProperty HomotopicalAlgebra
open scoped CGWH.modelCategory

universe u v

noncomputable section

example : ModelCategory CGWH.{u, v} := inferInstance

example (X : CGWH.{u, v}) : IsFibrant X := CGWH.modelCategory.allObjectsFibrant X

example : IsCofibrant CGWH.point.{u, v} := CGWH.point_isCofibrant

example : CGWH.cofibrantGenerationData.{u, v}.I =
    CGWH.realizedBoundaryInclusions.{u, v} := rfl

example : CGWH.cofibrantGenerationData.{u, v}.J =
    CGWH.realizedHornInclusions.{u, v} := rfl

example : ((monomorphisms SSet.{v}).strictMap SSet.toCGWH.{u, v}).rlp =
    trivialFibrations CGWH.{u, v} :=
  CGWH.modelCategory.cgwhRealizedMonomorphisms_rlp_eq

example : (SSet.anodyneExtensions.{v}.strictMap SSet.toCGWH.{u, v}).rlp =
    fibrations CGWH.{u, v} :=
  CGWH.modelCategory.cgwhRealizedAnodyneExtensions_rlp_eq

example (n : ℕ) : Cofibration (CGWH.realizedBoundaryInclusion.{v, u} n) := by
  rw [cofibration_iff, ← IsWeakFactorizationSystem.llp
    (W₁ := cofibrations CGWH.{u, v}) (W₂ := trivialFibrations CGWH.{u, v}),
    ← CGWH.cofibrantGenerationData.{u, v}.I_rlp]
  exact le_llp_rlp _ _ (CGWH.boundary_mem_realizedBoundaryInclusions n)

example (n : ℕ) (i : Fin (n + 2)) {X Y : CGWH.{u, v}} (p : X ⟶ Y) [Fibration p] :
    HasLiftingProperty (CGWH.realizedHornInclusion.{v, u} n i) p := by
  have hp : CGWH.realizedHornInclusions.{u, v}.rlp p := by
    change CGWH.cofibrantGenerationData.{u, v}.J.rlp p
    rw [CGWH.cofibrantGenerationData.{u, v}.J_rlp]
    exact (fibration_iff p).1 inferInstance
  exact hp _ (CGWH.horn_mem_realizedHornInclusions n i)

end
