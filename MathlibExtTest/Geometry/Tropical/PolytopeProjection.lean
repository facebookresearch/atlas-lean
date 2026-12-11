/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Tropical.PolytopeProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A tropical segment on a three-leaf tree ray -/

namespace TropicalPolytope

-- Distances between leaf pairs, with a common height of 8. Only the first cherry varies.
private def ray (t : ℝ) (i : Fin 3) : ℝ := if i = 0 then 8 - t else 8

private def vertices (t : ℝ) (k : Bool) := ray (if k then t else 3)

private theorem weight_ray {t : ℝ} (ht : 0 ≤ t) : weight (ray 0) (ray t) = 0 := by
  apply le_antisymm
  · have h := (le_weight_iff (ray 0) (ray t) _).mp le_rfl (1 : Fin 3)
    norm_num [ray] at h
    linarith
  · apply (le_weight_iff ..).mpr
    intro i
    by_cases hi : i = 0 <;> simp [ray, hi, ht]

private theorem combination_bool {I : Type*} (V : Bool → I → ℝ) (a : Bool → ℝ) (i : I) :
    combination V a i = max (a false + V false i) (a true + V true i) := by
  change Finset.univ.sup' Finset.univ_nonempty (fun k => a k + V k i) = _
  apply le_antisymm
  · apply (Finset.sup'_le_iff ..).mpr
    intro k _
    cases k
    · exact le_max_left ..
    · exact le_max_right ..
  · exact max_le (Finset.le_sup' (fun k => a k + V k i) (Finset.mem_univ false))
      (Finset.le_sup' (fun k => a k + V k i) (Finset.mem_univ true))

private theorem one_tree_loss {t : ℝ} (ht : 0 ≤ t) :
    fittingLoss [ray 0] (vertices t) = min t 3 := by
  have hp : project (vertices t) (ray 0) = ray (min t 3) := by
    funext i
    rw [project, combination_bool]
    simp only [vertices, Bool.false_eq_true, ite_false, ite_true, weight_ray ht,
      weight_ray (by norm_num : (0 : ℝ) ≤ 3), zero_add]
    by_cases hi : i = 0
    · simp only [ray, hi, ite_true]
      rcases le_total t 3 with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
      · rw [min_eq_right h, max_eq_left (by linarith)]
    · simp [ray, hi]
  simp only [fittingLoss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hp]
  have hm : (0 : ℝ) ≤ min t 3 := le_min ht (by norm_num)
  apply le_antisymm
  · apply (distance_le_iff ..).mpr
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [ray, hi, hj] <;> linarith
  · have h := (distance_le_iff (ray 0) (ray (min t 3)) _).mp le_rfl (0 : Fin 3) (1 : Fin 3)
    simpa [ray] using h

-- At the midpoint the loss is 2, strictly larger than the mean of 0 and 3.
example : (fittingLoss [ray 0] (vertices 0) + fittingLoss [ray 0] (vertices 4)) / 2 <
    fittingLoss [ray 0] (vertices 2) := by
  rw [one_tree_loss (by norm_num), one_tree_loss (by norm_num), one_tree_loss (by norm_num)]
  norm_num

end TropicalPolytope
