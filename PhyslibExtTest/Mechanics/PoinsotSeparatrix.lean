/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PoinsotSeparatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Critical momentum and angular-velocity sections

For moments `(1, 3/2, 3)` the reciprocal gaps coincide. The two signs give distinct
planes, and both sections contain each signed intermediate-axis point.
-/

open Mechanics.Poinsot Set

namespace PhyslibExtTest.Mechanics.PoinsotSeparatrix

example (s : Fin 2) : Nonempty (Circle ≃ₜ separatrix ![1, 3 / 2, 3] 3 s) :=
  (separatrix_geometry (a := 1) (b := 3 / 2) (c := 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) s).2.1

example (s : Fin 2) : separatrixCurve ![1, 3 / 2, 3] 3 s (Real.pi / 2) = ![0, 3, 0] := by
  simp [separatrixCurve]

example : ![2, 1, 2] ∈ range (separatrixCurve ![1, 3 / 2, 3] 3 0) ∧
    ![2, 1, 2] ∉ range (separatrixCurve ![1, 3 / 2, 3] 3 1) := by
  have h := separatrix_geometry (a := 1) (b := 3 / 2) (c := 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [(h 0).1, (h 1).1]
  have hp : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  norm_num [separatrix, momentumSphere, dotProduct, Fin.sum_univ_three, sign]
  linarith only [hp]

-- The inverse inertia map takes the common point (0,3,0) to (0,2,0).
example (s : Fin 2) :
    ![0, 2, 0] ∈ poinsotPolhode ![1, 3 / 2, 3] 3 3 ∩
      (momentum ![1, 3 / 2, 3] ⁻¹' separatrix ![1, 3 / 2, 3] 3 s) := by
  have eq := (separatrix_geometry (a := 1) (b := 3 / 2) (c := 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) s).2.2
  norm_num only [show (3 : ℝ) ^ 2 / (2 * (3 / 2)) = 3 by norm_num] at eq
  rw [eq]
  refine ⟨Real.pi / 2, ?_⟩
  funext i
  fin_cases i <;> norm_num [separatrixCurve]

end PhyslibExtTest.Mechanics.PoinsotSeparatrix
