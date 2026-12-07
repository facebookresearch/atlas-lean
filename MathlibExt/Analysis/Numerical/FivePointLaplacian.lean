/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval

/-!
# Five-point Laplacian on a square mesh

For `N ≥ 2`, the index `(i, j)` denotes the mesh point `(i / N, j / N)` on the unit square.
We use only the boundary points with an interior nearest neighbor, without corners or wraparound.

See Douglas N. Arnold, [*Lecture notes on Numerical Analysis of Partial Differential Equations*](https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf),
2017–2018 version, Chapter 2, §1, pp. 7–10, especially (2.2) and the stencil on p. 8.
There are `(N - 1)^2` interior equations, one for each interior point. On p. 9 the
notes define `M = (N - 1)^2`; the subsequent `M²` equation count is a typographical slip.
The matrix properties discussed in the notes are not asserted here.
-/

namespace MathlibExt.Analysis.Numerical.FivePointLaplacian

/-- The open square's interior mesh in integer indices, with both coordinates between
`1` and `N - 1` inclusive. -/
public def interiorMesh (N : ℕ) : Finset (ℤ × ℤ) :=
  let side := Finset.Icc (1 : ℤ) ((N : ℤ) - 1)
  side ×ˢ side

/-- The boundary mesh has one coordinate equal to `0` or `N`, and the other between `1`
and `N - 1` inclusive. It excludes the four corners. -/
public def boundaryMesh (N : ℕ) : Finset (ℤ × ℤ) :=
  let side := Finset.Icc (1 : ℤ) ((N : ℤ) - 1)
  let ends : Finset ℤ := {0, (N : ℤ)}
  (ends ×ˢ side) ∪ (side ×ˢ ends)

/-- The closed mesh is the union of the interior and the noncorner boundary meshes. -/
public def closedMesh (N : ℕ) : Finset (ℤ × ℤ) := interiorMesh N ∪ boundaryMesh N

/-- The interior mesh consists exactly of the indices with both coordinates in the
closed integer interval from `1` to `N - 1`. -/
public theorem mem_interiorMesh_iff (N : ℕ) (p : ℤ × ℤ) :
    p ∈ interiorMesh N ↔ 1 ≤ p.1 ∧ p.1 ≤ (N : ℤ) - 1 ∧
      1 ≤ p.2 ∧ p.2 ≤ (N : ℤ) - 1 := by
  simp only [interiorMesh, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- An index belongs to the boundary mesh exactly when one coordinate is an endpoint
and the other belongs to the interior interval. -/
public theorem mem_boundaryMesh_iff (N : ℕ) (p : ℤ × ℤ) :
    p ∈ boundaryMesh N ↔
      ((p.1 = 0 ∨ p.1 = (N : ℤ)) ∧ 1 ≤ p.2 ∧ p.2 ≤ (N : ℤ) - 1) ∨
      ((1 ≤ p.1 ∧ p.1 ≤ (N : ℤ) - 1) ∧ (p.2 = 0 ∨ p.2 = (N : ℤ))) := by
  simp only [boundaryMesh, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Icc]

/-- A closed-mesh index is either interior or a noncorner boundary index. -/
public theorem mem_closedMesh_iff (N : ℕ) (p : ℤ × ℤ) :
    p ∈ closedMesh N ↔ p ∈ interiorMesh N ∨ p ∈ boundaryMesh N := by
  simp only [closedMesh, Finset.mem_union]

/-- Shifting an interior index horizontally by one step, or leaving it unchanged,
lands in the closed mesh. -/
public theorem horizontal_mem {N : ℕ} (p : ↥(interiorMesh N)) (d : ℤ)
    (lo : -1 ≤ d) (hi : d ≤ 1) : (p.val.1 + d, p.val.2) ∈ closedMesh N := by
  obtain ⟨hx, hx', hy, hy'⟩ := (mem_interiorMesh_iff N p.val).mp p.property
  simp only [mem_closedMesh_iff, mem_interiorMesh_iff, mem_boundaryMesh_iff]
  omega

/-- Shifting an interior index vertically by one step, or leaving it unchanged,
lands in the closed mesh. -/
public theorem vertical_mem {N : ℕ} (p : ↥(interiorMesh N)) (d : ℤ)
    (lo : -1 ≤ d) (hi : d ≤ 1) : (p.val.1, p.val.2 + d) ∈ closedMesh N := by
  obtain ⟨hx, hx', hy, hy'⟩ := (mem_interiorMesh_iff N p.val).mp p.property
  simp only [mem_closedMesh_iff, mem_interiorMesh_iff, mem_boundaryMesh_iff]
  omega

/-- For the square mesh of width `h = 1 / N`, the five-point Laplacian sends a function
on the closed mesh to a function on the interior. At `(i, j)`, add its values at
`(i + 1, j)`, `(i - 1, j)`, `(i, j + 1)`, and `(i, j - 1)`, subtract four times its value
at `(i, j)`, and divide by `h²`. This is the positive-Laplacian sign convention `+Δ`. -/
public noncomputable def fivePointLaplacian (N : ℕ) (v : ↥(closedMesh N) → ℝ)
    (p : ↥(interiorMesh N)) : ℝ :=
  let east : ↥(closedMesh N) :=
    ⟨(p.val.1 + 1, p.val.2), horizontal_mem p 1 (by decide) (by decide)⟩
  let west : ↥(closedMesh N) :=
    ⟨(p.val.1 + (-1), p.val.2), horizontal_mem p (-1) (by decide) (by decide)⟩
  let north : ↥(closedMesh N) :=
    ⟨(p.val.1, p.val.2 + 1), vertical_mem p 1 (by decide) (by decide)⟩
  let south : ↥(closedMesh N) :=
    ⟨(p.val.1, p.val.2 + (-1)), vertical_mem p (-1) (by decide) (by decide)⟩
  let center : ↥(closedMesh N) := ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩
  (v east + v west + v north + v south - 4 * v center) / (1 / (N : ℝ)) ^ 2

/-- For any closed-mesh function, the five-point stencil uses its values at the four
axial neighbors and the center, with no need to extend the function off the mesh. -/
public theorem fivePointLaplacian_apply (N : ℕ) (v : ↥(closedMesh N) → ℝ)
    (p : ↥(interiorMesh N)) :
    fivePointLaplacian N v p =
      (v ⟨(p.val.1 + 1, p.val.2), horizontal_mem p 1 (by decide) (by decide)⟩ +
        v ⟨(p.val.1 + (-1), p.val.2), horizontal_mem p (-1) (by decide) (by decide)⟩ +
        v ⟨(p.val.1, p.val.2 + 1), vertical_mem p 1 (by decide) (by decide)⟩ +
        v ⟨(p.val.1, p.val.2 + (-1)), vertical_mem p (-1) (by decide) (by decide)⟩ -
        4 * v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩) /
        (1 / (N : ℝ)) ^ 2 := by
  simp only [fivePointLaplacian]

/-- On the restriction of a function on integer indices, stencil evaluation uses its
four nearest-neighbor values and its center value with the displayed mesh-width scaling. -/
public theorem fivePointLaplacian_apply_restrict (N : ℕ) (f : ℤ × ℤ → ℝ)
    (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (fun q => f q.val) p =
      (f (p.val.1 + 1, p.val.2) + f (p.val.1 - 1, p.val.2) +
        f (p.val.1, p.val.2 + 1) + f (p.val.1, p.val.2 - 1) - 4 * f p.val) /
        (1 / (N : ℝ)) ^ 2 := by
  simp only [fivePointLaplacian_apply, sub_eq_add_neg]

/-- A discrete Dirichlet solution has the prescribed Laplacian at each interior point
and the prescribed function value at each noncorner boundary point. -/
public def IsDiscreteDirichletSolution (N : ℕ) (f : ↥(interiorMesh N) → ℝ)
    (g : ↥(boundaryMesh N) → ℝ) (u : ↥(closedMesh N) → ℝ) : Prop :=
  (∀ p, fivePointLaplacian N u p = f p) ∧
    ∀ p, u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p

/-- For any closed-mesh function, the discrete Dirichlet problem is equivalent to the
interior stencil equations and agreement with the data on the noncorner boundary. -/
public theorem isDiscreteDirichletSolution_iff (N : ℕ) (f : ↥(interiorMesh N) → ℝ)
    (g : ↥(boundaryMesh N) → ℝ) (u : ↥(closedMesh N) → ℝ) :
    IsDiscreteDirichletSolution N f g u ↔
      (∀ p, fivePointLaplacian N u p = f p) ∧
      ∀ p, u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p := by
  simp only [IsDiscreteDirichletSolution]

/-- For a function on integer indices restricted to the closed mesh, the Dirichlet
boundary condition is simply agreement of the original function with the prescribed
boundary data; the interior equations are unchanged by that restriction. -/
public theorem isDiscreteDirichletSolution_restrict_iff (N : ℕ) (u : ℤ × ℤ → ℝ)
    (f : ↥(interiorMesh N) → ℝ) (g : ↥(boundaryMesh N) → ℝ) :
    IsDiscreteDirichletSolution N f g (fun p => u p.val) ↔
      (∀ p, fivePointLaplacian N (fun q => u q.val) p = f p) ∧
      ∀ p, u p.val = g p := by
  simp only [isDiscreteDirichletSolution_iff]

end MathlibExt.Analysis.Numerical.FivePointLaplacian
