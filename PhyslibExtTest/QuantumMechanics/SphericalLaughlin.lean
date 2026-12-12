/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.QuantumMechanics.SphericalLaughlin

/-!

# Tests for the spherical Laughlin sector energies and gaps

-/

@[expose] public section

open WantedExt.Physics

namespace PhyslibExtTest.QuantumMechanics.SphericalLaughlin

/-!

## A. Ground energies and gaps

-/

/-- The ground energy is the infimum of the energy on the unit sector. -/
example (Q k : ℕ) :
    (sphericalLaughlin_sectorEnergiesAndGaps Q).1.1 k =
      sInf (sphericalEnergy Q '' sphericalUnitSector Q k) :=
  ((sphericalLaughlin_sectorEnergiesAndGaps Q).2.2 k).1

/-- The neutral gap is the infimum over unit vectors orthogonal to the sector kernel. -/
example (Q k : ℕ) :
    (sphericalLaughlin_sectorEnergiesAndGaps Q).1.2.1 k =
      sInf (sphericalEnergy Q ''
        (sphericalUnitSector Q k ∩ (sphericalSectorKernel Q k).orthogonal)) :=
  ((sphericalLaughlin_sectorEnergiesAndGaps Q).2.2 k).2.1

/-- The charge gap is the second difference of the ground energies. -/
example (Q k : ℕ) :
    (sphericalLaughlin_sectorEnergiesAndGaps Q).1.2.2 k =
      (sphericalLaughlin_sectorEnergiesAndGaps Q).1.1 (k + 1) +
        (sphericalLaughlin_sectorEnergiesAndGaps Q).1.1 (k - 1) -
          2 * (sphericalLaughlin_sectorEnergiesAndGaps Q).1.1 k :=
  ((sphericalLaughlin_sectorEnergiesAndGaps Q).2.2 k).2.2

/-- At zero flux the Hamiltonian sum is empty, so every vector has zero energy. -/
example (x : sphericalFockSpace 0) : sphericalEnergy 0 x = 0 := by
  simp [sphericalEnergy]

/-!

## B. The `i < j` form of the pair annihilators

-/

/-- Each pair annihilator in the Hamiltonian is a sum over the pairs `i < j` with
coefficient `√2 b`. -/
example (Q p : ℕ) (hp : p ∈ Finset.range (2 * Q - 1)) :
    sphericalPairAnnihilator Q p =
      ∑ i : Fin (Q + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (Q + 1) => i < j),
        ((Real.sqrt 2 * sphericalPairCoefficient Q p i j : ℝ) : ℂ) •
          (sphericalAnnihilator Q j).comp (sphericalAnnihilator Q i) :=
  (sphericalLaughlin_sectorEnergiesAndGaps Q).2.1 p hp

end PhyslibExtTest.QuantumMechanics.SphericalLaughlin
