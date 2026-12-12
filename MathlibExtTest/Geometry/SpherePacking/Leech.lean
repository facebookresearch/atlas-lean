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

-- The basis matrix has determinant `2³⁶`, and its rows span `leechIntegral`.
example : basisMatrix.det = 2 ^ 36 :=
  det_basisMatrix

example : Submodule.span ℤ (Set.range basisMatrix) = leechIntegral :=
  span_basisMatrix

-- Inner products of vectors of `leechIntegral` are divisible by `8`.
example : 8 ∣ ∑ i, basisMatrix 0 i * basisMatrix 1 i :=
  eight_dvd_sum_mul (basisMatrix_mem 0) (basisMatrix_mem 1)

-- Only the parity of `m` matters in the Conway–Sloane conditions.
example {x : Fin 24 → ℤ} (h : IsLeechVector 1 x) : IsLeechVector (-1) x := by
  simpa using h.add_two_mul (-1)

-- The Golay part is additive.
example {x y : Fin 24 → ℤ} (hx : ∀ i, 2 ∣ x i - 1) (hy : ∀ i, 2 ∣ y i - 1) :
    golayPart (1 + 1) (x + y) = golayPart 1 x + golayPart 1 y :=
  golayPart_add hx hy

-- The `ℤ`-basis of the Leech lattice consists of the rows of `basisMatrix` divided by `√8`.
example (k : Fin 24) : (leechBasis k : EuclideanSpace ℝ (Fin 24)) = scaleMap (basisMatrix k) :=
  leechBasis_apply k

-- The Leech lattice packing bounds the sphere-packing constant in dimension 24 below.
example : ENNReal.ofReal (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) ≤
    MathlibExt.Geometry.euclideanPackingDensity 24 :=
  ofReal_le_euclideanPackingDensity_twentyFour
