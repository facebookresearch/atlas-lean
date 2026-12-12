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

Consumers of `Mechanics.spatialInertiaMatrix_spatialMomentum_kineticEnergy`: positive
definiteness for a body with identity inertia tensor and unit mass, and the kinetic energy of a
pure rotation and of a pure translation.
-/

public section

open Matrix Mechanics

namespace PhyslibExtTest.Mechanics.SpatialInertia

-- A body with identity inertia tensor and unit mass has a positive definite spatial inertia.
example : (fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
    ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  have h := spatialInertiaMatrix_spatialMomentum_kineticEnergy
    (PosDef.one (n := Fin 3) (R := ℝ)) one_pos
  simp only at h
  exact h.1

-- A pure rotation has kinetic energy `ω ⬝ᵥ I ω / 2`.
example (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (hI : I.PosDef) (hm : 0 < m) (ω : Fin 3 → ℝ) :
    1 / 2 * (Sum.elim ω 0 ⬝ᵥ
        fromBlocks I 0 0 (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ Sum.elim ω 0) =
      1 / 2 * (ω ⬝ᵥ I *ᵥ ω) := by
  have h := spatialInertiaMatrix_spatialMomentum_kineticEnergy hI hm
  simp only at h
  rw [← h.2 ω 0]
  simp

-- A pure translation has kinetic energy `m (v ⬝ᵥ v) / 2`.
example (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (hI : I.PosDef) (hm : 0 < m) (v : Fin 3 → ℝ) :
    1 / 2 * (Sum.elim 0 v ⬝ᵥ
        fromBlocks I 0 0 (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ Sum.elim 0 v) =
      1 / 2 * m * (v ⬝ᵥ v) := by
  have h := spatialInertiaMatrix_spatialMomentum_kineticEnergy hI hm
  simp only at h
  rw [← h.2 0 v]
  simp

end PhyslibExtTest.Mechanics.SpatialInertia
