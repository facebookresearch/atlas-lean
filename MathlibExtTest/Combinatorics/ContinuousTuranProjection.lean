/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranLargeCoordinateGap
import MathlibExt.Combinatorics.ContinuousTuranProjection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.NormNum

open MetaMathlibExt Set MeasureTheory

-- An empty pattern and its projection have no avoiding competitors.
example : 2 * opxD 1 2 (Fin.init '' (∅ : Set (Fin 2 → ℝ))) ≤ opxD 2 2 ∅ := by
  simp only [image_empty, opxD_empty, mul_zero, le_rfl]

-- The gap from (0, 0) to (3, 3) is wider than either side-length-two cube.
-- Compute both extremal values without using the projection inequality.
example :
    let p : Fin 2 → ℝ := fun _ => 3
    let q : Fin 2 → ℝ := fun _ => 0
    let P : Set (Fin 2 → ℝ) := {p, q}
    opxD 1 2 (Fin.init '' P) = 2 ∧ opxD 2 2 P = 4 := by
  intro p q P
  have hp : p ∈ P := by simp [P]
  have hq : q ∈ P := by simp [P]
  have hproj : (2 : ℝ) < Fin.init p (0 : Fin 1) - Fin.init q 0 := by
    change (2 : ℝ) < 3 - 0
    norm_num
  have hgap : (2 : ℝ) < p (0 : Fin 2) - q 0 := by
    change (2 : ℝ) < 3 - 0
    norm_num
  have h₁ := opxD_eq_pow_of_lt_sub (by norm_num)
    (mem_image_of_mem Fin.init hp) (mem_image_of_mem Fin.init hq) 0 hproj
  have h₂ := opxD_eq_pow_of_lt_sub (by norm_num) hp hq 0 hgap
  norm_num at h₁ h₂
  exact ⟨h₁, h₂⟩

-- At negative side length the left side is nonpositive, independently of the pattern.
example (P : Set (Fin 2 → ℝ)) : (-2 : ℝ) * opxD 1 (-2) (Fin.init '' P) ≤ opxD 2 (-2) P :=
  (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (opxD_nonneg ..)).trans (opxD_nonneg ..)

-- The cylinder with base length one and last-coordinate length two has area two.
example : volume.real (univ.pi fun i : Fin 2 => Ioo 0 (if i = 0 then (1 : ℝ) else 2)) = 2 := by
  rw [measureReal_def, Real.volume_pi_Ioo_toReal]
  · norm_num [Fin.prod_univ_two]
  · intro i
    by_cases hi : i = 0 <;> norm_num [hi]

example (P : Set (Fin 2 → ℝ)) : 2 * opxD 1 2 (Fin.init '' P) ≤ opxD 2 2 P :=
  mul_opxD_init_le 2 P

-- Projection from one dimension to zero dimensions is also in the public API.
example (P : Set (Fin 1 → ℝ)) : 2 * opxD 0 2 (Fin.init '' P) ≤ opxD 1 2 P :=
  mul_opxD_init_le 2 P
