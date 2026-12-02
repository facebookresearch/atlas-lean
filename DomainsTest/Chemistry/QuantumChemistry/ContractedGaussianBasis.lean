/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis

/-!
# Checks for contracted Cartesian Gaussian orbitals

The numerical constants below test the formulas; they are not tabulated STO-2G parameters.
-/

@[expose] public section

namespace Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

-- An s primitive has unit height at the centre, for every real exponent.
example (α : ℝ) (A : ℝ³) : primitiveCartesianGaussian 0 0 0 α A A = 1 := by
  simp [primitiveCartesianGaussian]

-- At (2,1,-2) the squared Euclidean radius is 9, not the squared sup norm 4.
private noncomputable def sample : ℝ³ := WithLp.toLp 2 ![2, 1, -2]

private theorem sample_sq : ‖sample‖ ^ 2 = 9 := by
  norm_num [EuclideanSpace.norm_sq_eq, sample, Fin.sum_univ_three]

example : primitiveCartesianGaussian 1 0 0 2 0 sample = 2 * Real.exp (-18) := by
  simp only [primitiveCartesianGaussian, sub_zero, sample_sq]
  norm_num [sample]

-- A pₓ primitive changes sign under reflection through any centre.
example (A r : ℝ³) : primitiveCartesianGaussian 1 0 0 2 A (2 • A - r) =
    -primitiveCartesianGaussian 1 0 0 2 A r := by
  simpa using primitive_inversion 1 0 0 2 A r

-- The d_yz angular factor at the same point is -2, and the whole shell has six members.
example : primitiveCartesianGaussian 0 1 1 1 0 sample = -2 * Real.exp (-9) := by
  simp only [primitiveCartesianGaussian, sub_zero, sample_sq]
  norm_num [sample]

example : (Finset.Nat.antidiagonalTuple 3 2).card = 6 := by rw [cartesianShell_card]

example (A r v : ℝ³) : primitiveCartesianGaussian 0 1 1 1 (A + v) (r + v) =
    primitiveCartesianGaussian 0 1 1 1 A r := primitive_translate 0 1 1 1 A r v

-- Different exponents, signed coefficients and nontrivial normalizations all matter here.
example : contractedCartesianGaussian 0 0 0 ![1, 2] ![2, -3] ![5, 7] 0 sample =
    10 * Real.exp (-9) - 21 * Real.exp (-18) := by
  norm_num [contractedCartesianGaussian, primitiveCartesianGaussian, Fin.sum_univ_two, sample_sq]
  ring

example (A r : ℝ³) : primitiveCartesianGaussian 0 1 1 1 A (2 • A - r) =
    primitiveCartesianGaussian 0 1 1 1 A r := by
  simpa using primitive_inversion 0 1 1 1 A r

example (A : ℝ³) : primitiveCartesianGaussian 1 0 0 2 A A = 0 :=
  primitive_at_center (l := 1) (m := 0) (n := 0) (by decide) 2 A

example (A r : ℝ³) : contractedCartesianGaussian 0 0 0 ![1, 1] ![1, -1] ![1, 1] A r = 0 := by
  simp [contractedCartesianGaussian, Fin.sum_univ_two]

example (α d N : Fin 0 → ℝ) (A r : ℝ³) : contractedCartesianGaussian 1 2 3 α d N A r = 0 := by
  simp [contractedCartesianGaussian]

-- Two identical physical s primitives are nonzero, but the pair is linearly dependent.
example (A : ℝ³) : ¬ LinearIndependent ℝ (fun _ : Fin 2 ↦ primitiveCartesianGaussian 0 0 0 1 A) :=
  fun h ↦ Fin.zero_ne_one (h.injective (show primitiveCartesianGaussian 0 0 0 1 A = _ from rfl))

example (A r v : ℝ³) :
    contractedCartesianGaussian 1 0 0 ![1, 2] ![2, -3] ![5, 7] (A + v) (r + v) =
      contractedCartesianGaussian 1 0 0 ![1, 2] ![2, -3] ![5, 7] A r :=
  contracted_translate ..

end Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis
