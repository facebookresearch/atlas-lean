/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.ShiftedGaussianMass
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for shifted lattice Gaussian mass

Applications of `Cslib.Crypto.DiscreteGaussian.shiftedGaussianMass_le` to the integer
lattice in two dimensions and to its rank-one subgroup, with centers inside and outside
the real span of that subgroup.
-/

namespace MathlibExtTest.ComputerScience.ShiftedGaussianMass

open Cslib.Crypto.DiscreteGaussian

private noncomputable def integerLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

private noncomputable def horizontalLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  integerLattice ⊓ (Submodule.span ℝ {(EuclideanSpace.basisFun (Fin 2) ℝ) 0}).restrictScalars ℤ

private instance : DiscreteTopology integerLattice := by
  unfold integerLattice
  infer_instance

private instance : DiscreteTopology horizontalLattice := by
  apply DiscreteTopology.of_continuous_injective
    (f := fun x : horizontalLattice => (⟨x.1, x.2.1⟩ : integerLattice))
  · exact continuous_subtype_val.subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z : integerLattice => (z : EuclideanSpace ℝ (Fin 2))) h)

example :
    gaussianMass 1 (WithLp.toLp 2 ![(1 / 3 : ℝ), 1 / 4])
        (integerLattice : Set (EuclideanSpace ℝ (Fin 2))) ≤
      gaussianMass 1 0 (integerLattice : Set (EuclideanSpace ℝ (Fin 2))) :=
  shiftedGaussianMass_le integerLattice 1 (by norm_num) _

example :
    gaussianMass 1 (WithLp.toLp 2 ![(1 / 3 : ℝ), 0])
        (horizontalLattice : Set (EuclideanSpace ℝ (Fin 2))) ≤
      gaussianMass 1 0 (horizontalLattice : Set (EuclideanSpace ℝ (Fin 2))) :=
  shiftedGaussianMass_le horizontalLattice 1 (by norm_num) _

example :
    gaussianMass 1 (WithLp.toLp 2 ![(1 / 3 : ℝ), 1 / 4])
        (horizontalLattice : Set (EuclideanSpace ℝ (Fin 2))) ≤
      gaussianMass 1 0 (horizontalLattice : Set (EuclideanSpace ℝ (Fin 2))) :=
  shiftedGaussianMass_le horizontalLattice 1 (by norm_num) _

end MathlibExtTest.ComputerScience.ShiftedGaussianMass
