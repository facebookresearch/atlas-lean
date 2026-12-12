/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.VertexModelEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Concrete single-cell energies and shared-junction counts for two adjacent squares. -/

open EpithelialVertexModel Complex
open scoped NNReal

private def unitCell : Mesh 1 4 := ⟨fun _ => 1, fun _ => ⟨id⟩⟩
private noncomputable def positions : Fin 4 → ℂ := ![0, 1, 1 + I, I]
private noncomputable def material (g : ℝ≥0) : Material := ⟨1, 2, by norm_num, g⟩

private theorem area_one (i : Fin 1) : (unitCell.cellPolygon positions i).shoelaceArea = 1 := by
  norm_num [Polygon.shoelaceArea, Mesh.cellPolygon, unitCell, positions, Fin.sum_univ_succ,
    finRotate_apply, Complex.areaForm, Complex.mul_im]

private theorem perimeter_four (i : Fin 1) :
    (unitCell.cellPolygon positions i).cyclicPerimeter = 4 := by
  norm_num [Polygon.cyclicPerimeter, Mesh.cellPolygon, unitCell, positions, Fin.sum_univ_succ,
    finRotate_apply, Complex.dist_eq]

-- The unit square, with its counterclockwise boundary, is a tiling of its closed convex hull.
example : unitCell.IsTilingOf positions (convexHull ℝ (Set.range positions)) := by
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;>
      norm_num [Mesh.cellPolygon, unitCell, positions, Complex.ext_iff] at *
  · rw [area_one]
    norm_num
  · intro j k
    change Fin 4 at j k
    fin_cases j <;> fin_cases k <;>
      norm_num [Mesh.cellPolygon, unitCell, positions, finRotate_apply, Complex.areaForm,
        Complex.mul_im]
  · simp [Mesh.cellPolygon, unitCell]

-- An unmatched perimeter costs nothing when its modulus vanishes, but costs one at modulus two.
example : unitCell.preferredEnergy (fun _ => material 0) (fun _ => 5) positions = 0 := by
  norm_num [Mesh.preferredEnergy, area_one, perimeter_four, material]

example : unitCell.preferredEnergy (fun _ => material 2) (fun _ => 5) positions = 1 := by
  norm_num [Mesh.preferredEnergy, area_one, perimeter_four, material]

example : IsMinOn (unitCell.preferredEnergy (fun _ => material 2) (fun _ => 4)) Set.univ
    positions := by
  apply Mesh.isMinOn_preferredEnergy_of_targets
  · exact area_one
  · exact fun i _ => perimeter_four i

-- Signed junction tension can make the unshifted energy negative, even on a genuine square.
example : unitCell.energy (fun _ => material 0) (fun _ => -1) positions = -8 := by
  have edges : unitCell.junctions = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by decide
  norm_num [Mesh.energy, edges, area_one, perimeter_four, material, Finset.sum_insert,
    junctionLength, positions, Sym2.lift_mk, Complex.dist_eq, Sym2.eq_iff]

private def strip : Mesh 2 6 where
  extra := fun _ => 1
  boundary := ![⟨![0, 1, 4, 3]⟩, ⟨![1, 2, 5, 4]⟩]

-- The common side occurs with opposite orientations, but is only one of seven junctions.
example : strip.junction ⟨0, 1⟩ = strip.junction ⟨1, 3⟩ := by decide
example : strip.junctions.card = 7 := by decide
example : (Finset.univ.filter fun s : strip.Side => strip.junction s = s(1, 4)).card = 2 := by
  decide
example : (Finset.univ.filter fun s : strip.Side => strip.junction s = s(0, 1)).card = 1 := by
  decide

example : shapeIndex ⟨1, by norm_num⟩ 4 = 4 ∧ shapeIndex ⟨9, by norm_num⟩ 12 = 4 := by
  norm_num [shapeIndex]
