/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.CellularNeighborhoods
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Planar window and clustering checks

Four cells have coordinates `(0,0), (1,0), (0,1), (2,1)` and types `0,0,1,1`. At the origin
both axial neighbors are at distance one. Choosing the horizontal or vertical neighbor gives
different frequency vectors; choosing the distant diagonal cell is not valid.
-/

namespace DomainsTest.Biology.Omics.CellularNeighborhoods

open Finset Domains.Biology.Omics.CellularNeighborhoods Cslib.MachineLearning.KMeans

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def xy (u v : ℝ) : Plane := WithLp.toLp 2 ![u, v]

private noncomputable def tissue : Fin 4 → Plane := ![xy 0 0, xy 1 0, xy 0 1, xy 2 1]

private def labels : Fin 4 → Fin 2 := ![0, 0, 1, 1]

private def windows : Fin 4 → Finset (Fin 4) := ![{0, 2}, {0, 1}, {0, 2}, {1, 3}]

private theorem distance_table (i j : Fin 4) : dist (tissue i) (tissue j) ^ 2 =
    (![![0, 1, 1, 5], ![1, 0, 2, 2], ![1, 2, 0, 4], ![5, 2, 4, 0]] : Fin 4 → Fin 4 → ℝ) i j := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [tissue, xy, Real.dist_eq]

private theorem windows_valid (i : Fin 4) : IsKnnWindow tissue i 2 (windows i) := by
  constructor
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · intro j hj l hl
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [distance_table, distance_table]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [windows] at *

/-- A different cutoff tie at the origin gives another valid window. -/
private theorem horizontal : IsKnnWindow tissue 0 2 {0, 1} := by
  refine ⟨by decide, by decide, ?_⟩
  intro j hj l hl
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [distance_table, distance_table]
  fin_cases j <;> fin_cases l <;> norm_num at *

example : ¬ IsKnnWindow tissue 0 2 {0, 3} := by
  intro h
  have h' := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (h.dist_le 3 (by decide) 1 (by decide))
  norm_num [distance_table] at h'

-- Even a coincident cell cannot replace the center itself.
example : ¬ IsKnnWindow (fun _ : Fin 4 => xy 0 0) 0 1 {1} := by
  intro h
  have := h.center_mem
  norm_num at this

example : ¬ ∃ W, IsKnnWindow tissue 0 0 W := by rw [exists_isKnnWindow_iff]; decide
example : ¬ ∃ W, IsKnnWindow tissue 0 5 W := by rw [exists_isKnnWindow_iff]; decide
example : IsKnnWindow tissue 0 4 univ := ⟨by decide, by decide, by simp⟩
example : IsKnnWindow tissue 0 1 {0} := by
  refine ⟨by decide, by decide, ?_⟩
  simp

-- Both choices remain valid after translation; the entire set of possible features is preserved.
example : IsKnnWindow (fun i => xy 3 5 + tissue i) 0 2 {0, 1} :=
  (isKnnWindow_isometry_iff (isometry_add_left (xy 3 5)) tissue 0 2 _).mpr horizontal

example : composition labels '' {W | IsKnnWindow (fun i => xy 3 5 + tissue i) 0 2 W} =
    composition labels '' {W | IsKnnWindow tissue 0 2 W} :=
  attainable_compositions_isometry (isometry_add_left (xy 3 5)) tissue labels 0 2

private theorem features : composition labels ∘ windows =
    ![xy (1/2) (1/2), xy 1 0, xy (1/2) (1/2), xy (1/2) (1/2)] := by
  funext i
  apply PiLp.ext
  intro t
  fin_cases i <;> fin_cases t <;> norm_num [Function.comp, composition, windows, labels, xy]

-- The alternative window is pure rather than mixed, so tie-breaking cannot be ignored.
example : composition labels {0, 1} ≠ composition labels (windows 0) := by
  intro h
  have h' := congrArg (fun v : Plane => v 0) h
  norm_num [composition, windows, labels] at h'

example : (composition labels (windows 0)).ofLp ∈
    Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) => ⇑p.weights) :=
  composition_mem_stdSimplex labels ⟨0, (windows_valid 0).center_mem⟩

example : (∑ t, composition labels (windows 0) t) = 1 ∧
    ∀ t, composition labels (windows 0) t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_composition labels ⟨0, (windows_valid 0).center_mem⟩,
    composition_apply_mem_Icc labels ⟨0, (windows_valid 0).center_mem⟩⟩

-- Swapping labels exchanges the coordinates of a pure window (it does not fix the vector).
example : composition (Equiv.swap (0 : Fin 2) 1 ∘ labels) {0, 1} = xy 0 1 := by
  apply PiLp.ext
  intro t
  fin_cases t <;> norm_num [composition, labels, xy, Function.comp_apply, Equiv.swap_apply_def]

/-- The canonical centroid of an empty cluster is not a probability vector. -/
example : (centroid (composition labels ∘ windows) ∅).ofLp ∉
    Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) => ⇑p.weights) := by
  rw [centroid_empty, Convexity.StdSimplex.range_toFun_comp_weights]
  simp

private def before : Fin 4 → Fin 2 := ![0, 0, 1, 1]

private def after : Fin 4 → Fin 2 := ![1, 0, 1, 1]

private theorem updated_centers : centers (composition labels ∘ windows) before =
    ![xy (3/4) (1/4), xy (1/2) (1/2)] := by
  have h0 : (univ.filter fun i => before i = 0) = {0, 1} := by decide
  have h1 : (univ.filter fun i => before i = 1) = {2, 3} := by decide
  funext r
  apply PiLp.ext
  intro t
  have hv (i : Fin 4) : composition labels (windows i) =
      ![xy (1/2) (1/2), xy 1 0, xy (1/2) (1/2), xy (1/2) (1/2)] i := congrFun features i
  fin_cases r <;> fin_cases t <;> norm_num [centers, h0, h1, centroid_composition_apply, hv, xy]

private theorem nearest_after : Nearest (composition labels ∘ windows)
    (centers (composition labels ∘ windows) before) after := by
  rw [updated_centers, features]
  intro i j
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  fin_cases i <;> fin_cases j <;>
    norm_num [after, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Fin.sum_univ_two, xy, Real.norm_eq_abs]

-- Updating centers reduces the cost from 3/2 to 1/4; nearest reassignment reduces it to 1/8.
example : cost (composition labels ∘ windows) before (fun _ => xy 1 0) = 3/2 ∧
    cost (composition labels ∘ windows) before (centers (composition labels ∘ windows) before) =
      1/4 ∧
    cost (composition labels ∘ windows) after (centers (composition labels ∘ windows) before) =
      1/8 := by
  rw [updated_centers, features]
  norm_num [cost, before, after, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, PiLp.sub_apply,
    Fin.sum_univ_two, xy, Real.norm_eq_abs]

example : cost (composition labels ∘ windows) after (centers (composition labels ∘ windows) before) ≤
    cost (composition labels ∘ windows) before (fun _ => xy 1 0) := by
  obtain ⟨_, ha, hμ⟩ := window_lloyd_update labels windows_valid before after (fun _ => xy 1 0)
    nearest_after
  exact ha.trans hμ

example : ∃ a : Fin 4 → Fin 2, IsCellularNeighborhoodPartition tissue labels 2 windows a :=
  exists_cellularNeighborhoodPartition labels windows_valid (by decide) (by decide)

end DomainsTest.Biology.Omics.CellularNeighborhoods
