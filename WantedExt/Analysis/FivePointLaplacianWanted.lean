/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.FivePointLaplacian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

namespace MathlibExt.Analysis.Numerical.FivePointLaplacian

open Classical in
/-- **The five-point Laplacian and its discrete Dirichlet matrix.** For `N ≥ 2`,
the existing meshes represent points `(m / N, n / N)` of the unit square with
mesh width `h = 1 / N`; the boundary mesh excludes the four corners. The existing
`fivePointLaplacian` adds the four axial neighbor values, subtracts four times
the center value, and divides by `h²`, the sum of the second differences in
the two coordinate directions.

There is a row-by-row enumeration `e` of the interior mesh, with the horizontal
coordinate varying fastest. Applying the stencil to each interior coordinate
function, zero on the boundary, gives a matrix `A` with `(N - 1)^2` rows and
columns. It is symmetric and negative definite, vanishes outside the three
adjacent block diagonals of block size `N - 1`, and has at most five nonzero
entries per row. Here negative definiteness is expressed as `(-A).PosDef`.
For arbitrary interior forcing `f`, boundary data `g`, and closed-mesh function
`u`, the discrete Dirichlet problem is exactly the boundary condition together
with this matrix system for the interior values. The boundary-only extension
`b` contributes `fivePointLaplacian N b` with a minus sign on the right-hand side.

Source: D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential
Equations*, University of Minnesota, MATH 8445–8446, 2017–2018 version, last
modified 22 March 2018, Chapter 2, Section 1: the meshes, problem (2.2),
five-point stencil, and matrix properties,
https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf. -/
theorem_wanted exists_rowMajor_dirichletMatrix (N : ℕ) (hN : 2 ≤ N) :
    ∃ e : Fin ((N - 1) ^ 2) ≃ ↥(interiorMesh N),
      (∀ i, (e i).val =
        (((i.val % (N - 1) : ℕ) : ℤ) + 1,
          ((i.val / (N - 1) : ℕ) : ℤ) + 1)) ∧
      (let A : Matrix (Fin ((N - 1) ^ 2)) (Fin ((N - 1) ^ 2)) ℝ :=
        fun i j => fivePointLaplacian N
          (fun q => if q.val = (e j).val then 1 else 0) (e i)
       A.IsSymm ∧ (-A).PosDef ∧
        (∀ i j : Fin ((N - 1) ^ 2),
          i.val / (N - 1) + 1 < j.val / (N - 1) ∨
            j.val / (N - 1) + 1 < i.val / (N - 1) → A i j = 0) ∧
        (∀ i, (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ 5) ∧
        (∀ (f : ↥(interiorMesh N) → ℝ) (g : ↥(boundaryMesh N) → ℝ)
            (u : ↥(closedMesh N) → ℝ),
          let b : ↥(closedMesh N) → ℝ :=
            fun q => if hq : q.val ∈ boundaryMesh N then g ⟨q.val, hq⟩ else 0
          IsDiscreteDirichletSolution N f g u ↔
            (∀ p : ↥(boundaryMesh N),
              u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p) ∧
            A.mulVec
              (fun j => u ⟨(e j).val,
                (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩) =
              fun i => f (e i) - fivePointLaplacian N b (e i)))

end MathlibExt.Analysis.Numerical.FivePointLaplacian
