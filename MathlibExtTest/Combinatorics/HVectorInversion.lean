/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HVectorInversion

open Finset
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.EulerianComplex
open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
  UpperBoundSimplicialSpheresProblem

namespace MathlibExtTest.Combinatorics.HVectorInversion

/-- The boundary of a triangle: a circle with three vertices and three edges. -/
private def triangleBoundary : Finset (Finset ℕ) :=
  {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

/-- The boundary of a tetrahedron: a two-sphere with four vertices, six edges and four
triangles. -/
private def tetrahedronBoundary : Finset (Finset ℕ) :=
  {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
    {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

-- The h-vector of the tetrahedron boundary is `(1, 1, 1, 1)`.
example : hVector tetrahedronBoundary 3 0 = 1 ∧ hVector tetrahedronBoundary 3 1 = 1 ∧
    hVector tetrahedronBoundary 3 2 = 1 ∧ hVector tetrahedronBoundary 3 3 = 1 := by
  decide

-- The six edges of the tetrahedron boundary from its h-vector: `6 = 3 + 2 + 1`.
example : ((facesOfCard tetrahedronBoundary 2).card : ℤ) =
    ∑ j ∈ range 3, ((3 - j).choose (2 - j) : ℤ) * hVector tetrahedronBoundary 3 j :=
  card_facesOfCard_eq_sum_choose_mul_hVector _ _ _

example : ∑ j ∈ range 3, ((3 - j).choose (2 - j) : ℤ) * hVector tetrahedronBoundary 3 j = 6 := by
  decide

-- The inversion needs no bound on the sizes of the members: here `d = 1` while the triangle
-- boundary has edges with two elements, and `W_2 = 3` is still recovered.
example : ((facesOfCard triangleBoundary 2).card : ℤ) =
    ∑ j ∈ range 3, ((1 - j).choose (2 - j) : ℤ) * hVector triangleBoundary 1 j :=
  card_facesOfCard_eq_sum_choose_mul_hVector _ _ _

example : ∑ j ∈ range 3, ((1 - j).choose (2 - j) : ℤ) * hVector triangleBoundary 1 j = 3 := by
  decide

-- The cyclic polytope `C(4, 3)` is the tetrahedron: its h-vector is `(1, 1, 1, 1)` and it has
-- six edges.
example : cyclicH 4 3 0 = 1 ∧ cyclicH 4 3 1 = 1 ∧ cyclicH 4 3 2 = 1 ∧ cyclicH 4 3 3 = 1 := by
  decide

example : cyclicPolytopeFaceCount 4 3 1 = 6 := by decide

-- The tetrahedron boundary attains the bound on the number of edges.
example : (facesOfCard tetrahedronBoundary 2).card ≤ cyclicPolytopeFaceCount 4 3 1 :=
  card_facesOfCard_le_cyclicPolytopeFaceCount (by decide)

/-- A symmetric sequence `(1, 2, 2, 1)`, read with `d = 3`. -/
private def symmSeq (j : ℕ) : ℤ := if j = 1 ∨ j = 2 then 2 else 1

-- With `n = 6`, the bounds `h_j ≤ C(2 + j, j)` are `(1, 3, 6, 10)` and `cyclicH 6 3` is
-- `(1, 3, 3, 1)`.
example {j : ℕ} (hj : j ≤ 3) : symmSeq j ≤ cyclicH 6 3 j :=
  le_cyclicH_of_symm (by decide) (by decide) hj

/-- The sequence `(1, 3, 6, 1)`: below the bounds `(1, 3, 6, 10)` but not symmetric. -/
private def asymmSeq (j : ℕ) : ℤ := if j = 1 then 3 else if j = 2 then 6 else 1

-- Without the symmetry `h_j = h_{d-j}`, the bound by `cyclicH` fails.
example : (∀ j ≤ 3, asymmSeq j ≤ ((6 - 3 - 1 + j).choose j : ℤ)) ∧
    ¬ asymmSeq 2 ≤ cyclicH 6 3 2 := by
  decide

end MathlibExtTest.Combinatorics.HVectorInversion
