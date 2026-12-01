/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranProjection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.NormNum

open MetaMathlibExt Set MeasureTheory

-- An empty pattern and its projection have no avoiding competitors.
example : 2 * opxD 1 2 (Fin.init '' (∅ : Set (Fin 2 → ℝ))) ≤ opxD 2 2 ∅ := by
  simp only [image_empty, opxD_empty, mul_zero, le_rfl]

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
