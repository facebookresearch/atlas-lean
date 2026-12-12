/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HPolyhedronRecessionCone
import Mathlib

/-!
# Tests for recession cones and lineality spaces

The theorem `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.recession_cone_hPolyhedron`
is applied to a translated halfspace with a free coordinate and a bounded interval.
An inconsistent system demonstrates the necessity of nonemptiness.
`MathlibExtTest.Combinatorics.HPolyhedronRecessionCone.halfspaceMatrix` defines
its translated halfspace, and
`MathlibExtTest.Combinatorics.HPolyhedronRecessionCone.halfspace_nonempty`
provides a feasible point.
-/

namespace MathlibExtTest.Combinatorics.HPolyhedronRecessionCone

open Matrix MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted
open scoped Pointwise

private def halfspaceMatrix : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]

private theorem halfspace_nonempty : (hPolyhedron halfspaceMatrix ![2]).Nonempty := by
  refine ⟨![1, 3], ?_⟩
  simp [hPolyhedron, halfspaceMatrix, mulVec, dotProduct, Fin.sum_univ_two,
    Pi.le_def]

example : recessionCone (hPolyhedron halfspaceMatrix ![2]) = {d | d 0 ≤ 0} := by
  rw [(recession_cone_hPolyhedron halfspaceMatrix ![2] halfspace_nonempty).1]
  ext d
  simp [polyhedralCone, hPolyhedron, halfspaceMatrix, mulVec, dotProduct,
    Fin.sum_univ_two, Pi.le_def]

example : linealitySpace (hPolyhedron halfspaceMatrix ![2]) = {d | d 0 = 0} := by
  rw [(recession_cone_hPolyhedron halfspaceMatrix ![2] halfspace_nonempty).2]
  ext d
  simp [halfspaceMatrix, mulVec, dotProduct, Fin.sum_univ_two, funext_iff]

example : ![-1, 4] ∈ recessionCone (hPolyhedron halfspaceMatrix ![2]) ∧
    ![1, 4] ∉ recessionCone (hPolyhedron halfspaceMatrix ![2]) ∧
    ![0, 4] ∈ linealitySpace (hPolyhedron halfspaceMatrix ![2]) := by
  obtain ⟨hrec, hlin⟩ := recession_cone_hPolyhedron halfspaceMatrix ![2] halfspace_nonempty
  rw [hrec, hlin]
  norm_num [polyhedralCone, hPolyhedron, halfspaceMatrix, mulVec, dotProduct,
    Fin.sum_univ_two, Pi.le_def, Fin.forall_fin_one, funext_iff]

example : recessionCone (hPolyhedron (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ)
      ![2, 1]) = {0} ∧
    linealitySpace (hPolyhedron (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ)
      ![2, 1]) = {0} := by
  have hne : (hPolyhedron (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ) ![2, 1]).Nonempty := by
    refine ⟨![1], ?_⟩
    norm_num [hPolyhedron, mulVec, dotProduct, Pi.le_def, Fin.forall_fin_two]
  obtain ⟨hrec, hlin⟩ := recession_cone_hPolyhedron _ _ hne
  rw [hrec, hlin]
  constructor
  · ext d
    suffices h : (d 0 ≤ 0 ∧ 0 ≤ d 0) ↔ d 0 = 0 by
      simpa [polyhedralCone, hPolyhedron, mulVec, dotProduct, Pi.le_def,
        Fin.forall_fin_two, funext_iff] using h
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
  · ext d
    simp [mulVec, dotProduct, funext_iff, Fin.forall_fin_two]

example : recessionCone (hPolyhedron (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ)
      ![0, -1]) = Set.univ ∧
    recessionCone (hPolyhedron (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ)
      ![0, -1]) ≠ polyhedralCone (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ) := by
  have hempty : hPolyhedron (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ) ![0, -1] = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h₀ := hx 0
    have h₁ := hx 1
    norm_num [mulVec, dotProduct] at h₀ h₁
    linarith
  have hrec : recessionCone (hPolyhedron (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ)
      ![0, -1]) = Set.univ := by
    simp [hempty, recessionCone]
  refine ⟨hrec, ?_⟩
  rw [hrec]
  intro h
  have hd : ![1] ∈ polyhedralCone (![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ) :=
    h ▸ Set.mem_univ _
  norm_num [polyhedralCone, hPolyhedron, mulVec, dotProduct, Pi.le_def,
    Fin.forall_fin_two] at hd

end MathlibExtTest.Combinatorics.HPolyhedronRecessionCone
