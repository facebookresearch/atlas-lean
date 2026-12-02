/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Normed.Group.Real
import MathlibExt.Topology.MetricSpace.OrbitDistance

/-! # Orbit distance for the sign action on the real line

The two integer units act by the identity and negation. Distinct points in the same orbit have
orbit distance zero; the two orbits of 1 and 2 have distance one.
-/

open IsometryEquiv Set

private noncomputable def signs : ℤˣ →* (ℝ ≃ᵢ ℝ) where
  toFun g := { MulAction.toPerm g with
    isometry_toFun := Isometry.of_dist_eq fun x y => by
      change dist (g • x) (g • y) = dist x y
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_units_zsmul] }
  map_one' := IsometryEquiv.ext fun x => one_smul _ x
  map_mul' g h := IsometryEquiv.ext fun x => mul_smul g h x

private theorem finiteDistances (x y : ℝ) : (range fun g => dist x (signs g y)).Finite := by
  apply ((finite_singleton (dist x (-y))).insert (dist x y)).subset
  rintro _ ⟨g, rfl⟩
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signs, Units.smul_def]

-- The nonidentity unit takes -1 to 1, although their ordinary distance is 2.
private theorem opposite_points : orbitDist signs 1 (-1) = 0 ∧ dist (1 : ℝ) (-1) = 2 := by
  constructor
  · apply (orbitDist_eq_zero_iff _ (finiteDistances _ _)).mpr
    exact ⟨-1, by norm_num [signs, Units.smul_def]⟩
  · norm_num [Real.dist_eq]

-- An attaining sign cannot be negation here: that candidate has distance 3 while the
-- identity has distance 1. In particular the orbit distance does not collapse distinct orbits.
private theorem different_magnitudes : orbitDist signs 1 2 = 1 := by
  obtain ⟨g, hg⟩ := orbitDist_attained signs (finiteDistances 1 2)
  have upper := orbitDist_le signs (1 : ℝ) 2 1
  rcases Int.units_eq_one_or g with rfl | rfl <;>
    norm_num [signs, Units.smul_def, Real.dist_eq] at hg upper ⊢ <;> linarith
