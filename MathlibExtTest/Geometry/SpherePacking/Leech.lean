/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.Leech.Density

open MathlibExt.Geometry.SpherePacking.Leech

-- `(1, …, 1, -3) / √8` lies in the Leech lattice and has squared norm `4`, the minimum.
example : scaleMap (basisMatrix 0) ∈ leechLattice :=
  Submodule.mem_map_of_mem (basisMatrix_mem 0)

example : ‖scaleMap (basisMatrix 0)‖ ^ 2 = 4 := by
  have h : (∑ i, basisMatrix 0 i ^ 2 : ℤ) = 32 := by decide
  rw [norm_sq_scaleMap, h]
  norm_num

-- The minimal vector is a center of the Leech lattice packing.
example : scaleMap (basisMatrix 0) ∈ leechLatticePacking.centers :=
  Submodule.mem_map_of_mem (basisMatrix_mem 0)

-- The lattice has covolume `1` and no roots.
example : ZLattice.covolume leechLattice = 1 :=
  covolume_leechLattice

example {v : EuclideanSpace ℝ (Fin 24)} (hv : v ∈ leechLattice) (h : ‖v‖ ^ 2 = 2) : v = 0 := by
  by_contra h0
  have := four_le_norm_sq hv h0
  linarith

-- The open unit balls about its points are disjoint, and the Leech lattice packing has density
-- `π¹²/12!`.
example : MathlibExt.Geometry.KeplerPackingComparison.IsPacking
    (leechLattice : Set (EuclideanSpace ℝ (Fin 24))) :=
  isPacking_leechLattice

example : leechLatticePacking.upperDensity =
    ENNReal.ofReal (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) :=
  upperDensity_leechLatticePacking
