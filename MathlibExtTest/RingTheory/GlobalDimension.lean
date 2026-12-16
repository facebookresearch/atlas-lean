/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.GlobalDimension
public import MathlibExt.Algebra.Category.ModuleCat.PIDGlobalDimension
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tests for the global dimension of a ring

Checks `HasGlobalDimensionLE`, `globalDimension` and `globalDimension_le_iff` on a field
(global dimension `0`), on `ℤ` (global dimension at most `1`, from the principal ideal domain
bound) and on a ring with no finite bound (global dimension `∞`).
-/

@[expose] public section

open CategoryTheory MathlibExt.RingTheory.GlobalDimension

universe u

-- Over a field every module is free, hence projective, so the global dimension is `0`.
example (K : Type u) [Field K] : HasGlobalDimensionLE K 0 := fun M =>
  Projective.projectiveDimension_le_zero M

example (K : Type u) [Field K] : globalDimension K = 0 := by
  apply le_antisymm
  · exact_mod_cast (globalDimension_le_iff K 0).mpr fun M =>
      Projective.projectiveDimension_le_zero M
  · exact zero_le

-- A principal ideal domain has global dimension at most `1`.
example : globalDimension ℤ ≤ 1 := by
  refine (globalDimension_le_iff ℤ 1).mpr fun M => ?_
  exact (projectiveDimension_le_iff M 1).mpr
    (ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing M)

-- Bounds are monotone, so the `ℤ` bound gives every larger bound.
example (n : ℕ) (hn : 1 ≤ n) : HasGlobalDimensionLE ℤ n :=
  HasGlobalDimensionLE.mono hn fun M =>
    (projectiveDimension_le_iff M 1).mpr
      (ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing M)

-- With no finite bound the infimum is empty and the global dimension is `∞`.
example (R : Type u) [CommRing R] (h : ∀ n, ¬ HasGlobalDimensionLE R n) :
    globalDimension R = ⊤ := by
  simp [globalDimension, h]

-- Conversely, a global dimension below `∞` comes from a finite bound.
example (R : Type u) [CommRing R] (n : ℕ) (h : globalDimension R = n) :
    HasGlobalDimensionLE R n :=
  (globalDimension_le_iff R n).mp h.le
