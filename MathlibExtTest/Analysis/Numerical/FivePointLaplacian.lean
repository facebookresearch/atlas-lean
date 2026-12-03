/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.FivePointLaplacian
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Numerical.FivePointLaplacian

open MathlibExt.Analysis.Numerical.FivePointLaplacian

private theorem center_mem : ((1, 1) : ℤ × ℤ) ∈ interiorMesh 2 := by
  norm_num [mem_interiorMesh_iff]

private theorem edge_mem : ((0, 1) : ℤ × ℤ) ∈ boundaryMesh 2 := by
  norm_num [mem_boundaryMesh_iff]

example : ((0, 0) : ℤ × ℤ) ∉ closedMesh 2 := by
  norm_num [mem_closedMesh_iff, mem_interiorMesh_iff, mem_boundaryMesh_iff]

example : ((-1, 1) : ℤ × ℤ) ∉ closedMesh 2 := by
  norm_num [mem_closedMesh_iff, mem_interiorMesh_iff, mem_boundaryMesh_iff]

private def values (p : ℤ × ℤ) : ℝ :=
  if p = (2, 1) then 1 else if p = (0, 1) then 2 else if p = (1, 2) then 4
  else if p = (1, 0) then 8 else if p = (1, 1) then 3 else 0

-- With h = 1/2, this is (1 + 2 + 4 + 8 - 4 * 3) / (1/2)^2 = 12.
example : fivePointLaplacian 2 (fun p => values p.val) ⟨(1, 1), center_mem⟩ = 12 := by
  rw [fivePointLaplacian_apply_restrict]
  norm_num [values, Prod.ext_iff]

-- Zero Dirichlet data admit the zero function, but changing just the boundary data does not.
private def zeroValues (_ : ℤ × ℤ) : ℝ := 0

example : IsDiscreteDirichletSolution 2 (fun _ => 0) (fun _ => 0)
    (fun p => zeroValues p.val) := by
  apply (isDiscreteDirichletSolution_restrict_iff 2 zeroValues _ _).mpr
  refine ⟨fun p => ?_, fun _ => rfl⟩
  rw [fivePointLaplacian_apply_restrict 2 zeroValues p]
  norm_num [zeroValues]

example : ¬ IsDiscreteDirichletSolution 2 (fun _ => 0) (fun _ => 1)
    (fun p => zeroValues p.val) := by
  intro h
  have hh := (isDiscreteDirichletSolution_restrict_iff 2 zeroValues _ _).mp h
  have h₀ : (0 : ℝ) = 1 := hh.2 ⟨(0, 1), edge_mem⟩
  norm_num at h₀

private def center : ↥(interiorMesh 2) := ⟨(1, 1), center_mem⟩

private def east : ↥(closedMesh 2) :=
  ⟨(2, 1), horizontal_mem center 1 (by decide) (by decide)⟩

-- This function is defined by equality of closed-mesh points, not by restricting
-- a function on all integer indices. Only its east neighbor is nonzero.
private def eastMass (p : ↥(closedMesh 2)) : ℝ := if p = east then 3 else 0

example : fivePointLaplacian 2 eastMass center = 12 := by
  rw [fivePointLaplacian_apply]
  norm_num [eastMass, east, center, Subtype.ext_iff, Prod.ext_iff]

-- With zero mesh and boundary data, changing only the interior forcing is detected.
example : ¬ IsDiscreteDirichletSolution 2 (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
  intro h
  have hi := ((isDiscreteDirichletSolution_iff 2 _ _ _).mp h).1 center
  rw [fivePointLaplacian_apply] at hi
  norm_num at hi

end MathlibExtTest.Analysis.Numerical.FivePointLaplacian
