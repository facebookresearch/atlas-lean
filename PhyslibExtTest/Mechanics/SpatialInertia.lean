/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Mechanics.SpatialInertia

/-!
# Spatial inertia checks

Consumers of `Mechanics.spatialInertiaMatrix`: positive definiteness for a body with identity
inertia tensor and unit mass, the kinetic energy of a pure rotation and of a pure translation,
and the spatial momentum of a pure translation.
-/

public section

open Matrix Mechanics

namespace PhyslibExtTest.Mechanics.SpatialInertia

-- A body with identity inertia tensor and unit mass has a positive definite spatial inertia.
example : (spatialInertiaMatrix 1 1).PosDef :=
  posDef_spatialInertiaMatrix PosDef.one one_pos

-- A pure rotation has kinetic energy `ω ⬝ᵥ I ω / 2`.
example (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (ω : Fin 3 → ℝ) :
    1 / 2 * (Sum.elim ω 0 ⬝ᵥ spatialInertiaMatrix I m *ᵥ Sum.elim ω 0) =
      1 / 2 * (ω ⬝ᵥ I *ᵥ ω) := by
  rw [half_dotProduct_spatialInertiaMatrix_mulVec]
  simp

-- A pure translation has kinetic energy `m (v ⬝ᵥ v) / 2`.
example (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (v : Fin 3 → ℝ) :
    1 / 2 * (Sum.elim 0 v ⬝ᵥ spatialInertiaMatrix I m *ᵥ Sum.elim 0 v) =
      1 / 2 * m * (v ⬝ᵥ v) := by
  rw [half_dotProduct_spatialInertiaMatrix_mulVec]
  simp

-- The spatial momentum of a pure translation is `(0, m v)`.
example (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (v : Fin 3 → ℝ) :
    spatialMomentum I m (Sum.elim 0 v) = Sum.elim (0 : Fin 3 → ℝ) (m • v) := by
  simp [spatialMomentum, spatialInertiaMatrix, fromBlocks_mulVec, smul_mulVec]

end PhyslibExtTest.Mechanics.SpatialInertia
