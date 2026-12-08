/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RNABranchingPolytope

/-!
# Tests for the RNA branching polytope

Concrete positive and negative examples for the plane-tree statistics, the count vectors, the
RNA polytope and its defining inequalities, normal cones, the loop energy, lattice points and
open triangles.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Biology.ComputationalBiology.RNABranchingPolytope

open Domains.Biology.ComputationalBiology.RNABranchingPolytope

theorem star3_mem : starTree 3 ∈ {t | numEdges t = 3 ∧
    countVector t = (((3 : ℕ) : ℝ), ((3 : ℕ) : ℝ), (0 : ℝ))} := by
  rw [trees_eq_starTree]; rfl

theorem path4_mem : pathTree 4 ∈ {t | numEdges t = 4 ∧
    countVector t = ((1 : ℝ), (1 : ℝ), ((4 : ℕ) : ℝ) - 1)} := by
  rw [trees_eq_pathTree (by norm_num)]; rfl

theorem broom5_mem : broomTree 5 ∈ {t | numEdges t = 5 ∧
    countVector t = ((1 : ℝ), ((5 : ℕ) : ℝ) - 1, (0 : ℝ))} := by
  rw [trees_eq_broomTree (by norm_num)]; rfl

/-! ### Plane-tree statistics -/

example : numEdges (starTree 3) = 3 := star3_mem.1
example : numEdges (pathTree 4) ≠ 3 := by rw [path4_mem.1]; norm_num

example : rootDegree (starTree 3) = 3 := by simp [rootDegree, starTree]
example : rootDegree (pathTree 4) ≠ 3 := by simp [rootDegree, pathTree]

example : numVerticesWithChildren 3 (starTree 3) = 1 := by
  simp [numVerticesWithChildren, starTree, leaf]
example : numVerticesWithChildren 0 (starTree 3) = 3 := by
  simp [numVerticesWithChildren, starTree, leaf]
example : numVerticesWithChildren 1 (starTree 3) ≠ 1 := by
  simp [numVerticesWithChildren, starTree, leaf]

/-- The root is not counted: the star has one vertex with three children, but no non-root
vertex with three children. -/
example : nonRootCount 3 (starTree 3) = 0 := by
  simp [nonRootCount, numVerticesWithChildren, starTree, leaf]
example : nonRootCount 0 (starTree 3) = 3 := by
  simp [nonRootCount, numVerticesWithChildren, starTree, leaf]
example : nonRootCount 1 (pathTree 2) = 1 := by
  simp [nonRootCount, numVerticesWithChildren, pathTree, leaf]
example : nonRootCount 0 (pathTree 2) ≠ 2 := by
  simp [nonRootCount, numVerticesWithChildren, pathTree, leaf]

example : numEdges leaf = 0 := by
  simp [numEdges, leaf, Cslib.Algorithms.Lean.EulerTourTree.Tree.size]
example : leaf ≠ starTree 1 := by simp [leaf, starTree]

example : countVector (broomTree 5) = ((1 : ℝ), (4 : ℝ), (0 : ℝ)) := by
  rw [broom5_mem.2]; norm_num
example : countVector (broomTree 5) ≠ ((5 : ℝ), (5 : ℝ), (0 : ℝ)) := by
  rw [broom5_mem.2]; norm_num

example : starTree 2 ≠ pathTree 2 := by simp [starTree, pathTree, leaf]

/-! ### Energies -/

example : dot (1, 2, 3) (4, 5, 6) = 32 := by norm_num [dot]
example : dot (1, 2, 3) (4, 5, 6) ≠ 31 := by norm_num [dot]

example : branchingEnergy (1, 0, 0) (starTree 3) = 3 := by
  rw [branchingEnergy, star3_mem.2]; norm_num [dot]
example : branchingEnergy (0, 1, 0) (pathTree 4) ≠ 4 := by
  rw [branchingEnergy, path4_mem.2]; norm_num [dot]

/-- With only the hairpin weight `a₀ = 1`, the star with three edges has energy `3`. -/
example : loopEnergy 1 0 0 0 0 (starTree 3) = 3 := by
  rw [loopEnergy_eq, star3_mem.1, branchingEnergy, star3_mem.2]; norm_num [dot]

/-- With only the multiloop offset `c₂ = 1`, the broom with five edges has energy `1`: it has
exactly one multiloop. -/
example : loopEnergy 0 0 0 0 1 (broomTree 5) = 1 := by
  rw [loopEnergy_eq, broom5_mem.1, branchingEnergy, broom5_mem.2]; norm_num [dot]
example : loopEnergy 0 0 0 0 1 (broomTree 5) ≠ 0 := by
  rw [loopEnergy_eq, broom5_mem.1, branchingEnergy, broom5_mem.2]; norm_num [dot]

/-! ### The polytope -/

theorem apex5_mem : ((1 : ℝ), (3 : ℝ), (0 : ℝ)) ∈ rnaPolytope 5 := by
  rw [rnaPolytope_eq_convexHull_of_odd (by norm_num) (by decide)]
  apply subset_convexHull
  left
  norm_num

example : ((1 : ℝ), (3 : ℝ), (0 : ℝ)) ∈ rnaPolytope 5 := apex5_mem
example : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ rnaPolytope 5 := by
  rw [rnaPolytope_eq_branchingInequalities (by norm_num)]
  rintro ⟨-, h, -⟩
  norm_num at h

example : ((2 : ℝ), (3 : ℝ), (1 : ℝ)) ∈ branchingInequalities 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd h (by decide)⟩
example : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∉ branchingInequalities 5 := by
  rintro ⟨h, -⟩
  norm_num at h

/-- For even `n` the fifth inequality matters: the point `(1, 7/2, 0)` satisfies the first four
inequalities for `n = 6` but not `d₀ + d₁ ≥ 4`. -/
example : ((1 : ℝ), (7 / 2 : ℝ), (0 : ℝ)) ∉ branchingInequalities 6 := by
  rintro ⟨-, -, -, -, h⟩
  have := h (by decide)
  norm_num at this
example : ((1 : ℝ), (3 : ℝ), (1 : ℝ)) ∈ branchingInequalities 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num⟩

example : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ coneSpan (1, 0, 0) (0, 1, 0) (0, 0, 1) :=
  ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num⟩
example : ((-1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ coneSpan (1, 0, 0) (0, 1, 0) (0, 0, 1) := by
  rintro ⟨a, b, c, ha, -, -, h⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
  linarith [h.1]

/-- The exterior-loop weight `(1, 0, 0)` is minimized over `P₅` at the apex `(1, 3, 0)`. -/
example : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ normalCone (rnaPolytope 5) (1, 3, 0) := by
  have h := (normalCone_rnaPolytope_of_odd (n := 5) (by norm_num) (by decide)).1
  norm_num at h
  rw [h]
  exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num⟩
/-- The weight `(-1, 0, 0)` is not minimized at the apex: the all-hairpin vertex `(5, 5, 0)`
does better. -/
example : ((-1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ normalCone (rnaPolytope 5) (1, 3, 0) := by
  intro h
  have hF : ((5 : ℝ), (5 : ℝ), (0 : ℝ)) ∈ rnaPolytope 5 := by
    rw [rnaPolytope_eq_convexHull_of_odd (by norm_num) (by decide)]
    apply subset_convexHull
    right; right; right
    norm_num
  have := h _ hF
  norm_num [dot] at this

/-! ### Lattice points and open triangles -/

example : latticePoint (1, 2, 3) = ((1 : ℝ), (2 : ℝ), (3 : ℝ)) := by norm_num [latticePoint]
example : latticePoint (1, 2, 3) ≠ ((1 : ℝ), (2 : ℝ), (4 : ℝ)) := by norm_num [latticePoint]

example : ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 3 : ℝ)) ∈ openTriangle (1, 0, 0) (0, 1, 0) (0, 0, 1) :=
  ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
example : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ openTriangle (1, 0, 0) (0, 1, 0) (0, 0, 1) := by
  rintro ⟨a, b, c, -, hb, -, -, h⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
  linarith [h.2.1]

/-- For `n = 5` there are `C₂ = 2` minimal-branching trees. -/
example : Set.ncard {t | numEdges t = 5 ∧
    countVector t = ((1 : ℝ), (((5 : ℕ) : ℝ) + 1) / 2, (0 : ℝ))} = 2 := by
  rw [ncard_trees_eq_catalan (by decide), show (5 - 1) / 2 = 2 from rfl, catalan_two]

/-! ### Direct evaluations of the definitions -/

example : countVector (starTree 3) = ((3 : ℝ), (3 : ℝ), (0 : ℝ)) := by
  simp [countVector, rootDegree, nonRootCount, numVerticesWithChildren, starTree, leaf]

example : numEdges (pathTree 3) = 3 := by
  simp [numEdges, pathTree, leaf, Cslib.Algorithms.Lean.EulerTourTree.Tree.size]

example : nonRootCount 0 (broomTree 5) = 4 := by
  simp [nonRootCount, numVerticesWithChildren, broomTree, leaf]

example : countVector (starTree 5) ∈ rnaPolytope 5 :=
  subset_convexHull ℝ _ ⟨starTree 5,
    by simp [numEdges, starTree, leaf, Cslib.Algorithms.Lean.EulerTourTree.Tree.size], rfl⟩

/-- With only the multiloop helix weight `a₂ = 1`, the broom with five edges has energy
`c₂ + a₂ (4 + 1) = 5`: its one multiloop has four children. -/
example : loopEnergy 0 0 1 0 0 (broomTree 5) = 5 := by
  have he : numEdges (broomTree 5) = 5 := by
    simp [numEdges, broomTree, leaf, Cslib.Algorithms.Lean.EulerTourTree.Tree.size]
  rw [loopEnergy, he, show Finset.Icc 2 5 = {2, 3, 4, 5} by decide]
  simp [Finset.sum_insert, nonRootCount, numVerticesWithChildren, broomTree, leaf]
  norm_num

example : ((1 : ℝ), (4 : ℝ), (1 : ℝ)) ∉ branchingInequalities 5 := by
  rintro ⟨-, -, h, -⟩
  norm_num at h

example : ((1 : ℝ), (4 : ℝ), (-1 : ℝ)) ∉ branchingInequalities 5 := by
  rintro ⟨-, -, -, h, -⟩
  norm_num at h

example : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈
    normalCone {((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1, 0, 0)} (0, 0, 0) := by
  rintro y (rfl | rfl) <;> norm_num [dot]

end DomainsTest.Biology.ComputationalBiology.RNABranchingPolytope
