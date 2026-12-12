/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UpperBoundSimplicialSpheres

open MathlibExt.Combinatorics.SimplicialSphereShared
open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
  UpperBoundSimplicialSpheresProblem

namespace MathlibExtTest.Combinatorics.UpperBoundSimplicialSpheres

-- A simplicial `0`-sphere has at most two vertices.
example (X : FiniteSimplicialSphere 1) : faceCount X 0 ≤ 2 := by
  have h := upper_bound_theorem_simplicial_spheres X rfl (by norm_num : 0 < 1)
  simpa [cyclicPolytopeFaceCount, cyclicH, Finset.sum_range_succ] using h

-- For circles (`d = 2`) with `n ≥ 3` vertices the bounds on vertices and on edges are both `n`,
-- so a simplicial circle has at most as many edges as vertices.
example {n : ℕ} (hn : 3 ≤ n) :
    cyclicPolytopeFaceCount n 2 0 = n ∧ cyclicPolytopeFaceCount n 2 1 = n := by
  simp only [cyclicPolytopeFaceCount, cyclicH, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose_one_right]
  omega

example (X : FiniteSimplicialSphere 2) (hn : 3 ≤ faceCount X 0) :
    faceCount X 1 ≤ faceCount X 0 := by
  have h := upper_bound_theorem_simplicial_spheres X rfl (by norm_num : 1 < 2)
  simp only [cyclicPolytopeFaceCount, cyclicH, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose_one_right] at h
  omega

-- The cyclic polytope `C(6, 3)` has 12 edges and 8 triangles, as the octahedron does.
example : cyclicPolytopeFaceCount 6 3 1 = 12 ∧ cyclicPolytopeFaceCount 6 3 2 = 8 := by decide

-- A simplicial 2-sphere with `n ≥ 4` vertices has at most `3n - 6` edges.
example (X : FiniteSimplicialSphere 3) (hn : 4 ≤ faceCount X 0) :
    faceCount X 1 ≤ 3 * faceCount X 0 - 6 := by
  have h := upper_bound_theorem_simplicial_spheres X rfl (by norm_num : 1 < 3)
  simp only [cyclicPolytopeFaceCount, cyclicH, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose_one_right] at h
  omega

end MathlibExtTest.Combinatorics.UpperBoundSimplicialSpheres
