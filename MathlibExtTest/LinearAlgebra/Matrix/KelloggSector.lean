/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KelloggSector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix Complex

-- In order two the strict angle excludes the imaginary axis, not only the negative reals.
example (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ s : Finset (Fin 2), 0 < (A.submatrix (Subtype.val : s → Fin 2) Subtype.val).det)
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : 0 < z.re := by
  obtain ⟨nz, angle⟩ := abs_arg_lt_pi_sub_pi_div_of_pos_principalMinors (by decide) hA hz
  apply Or.resolve_right (abs_arg_lt_pi_div_two_iff.mp ?_) nz
  norm_num at angle; linarith

-- In order three, positive principal minors no longer force positive stability.
-- Otherwise π/2 would be an upper bound strictly below the least upper bound 2π/3.
example : ∃ (A : Matrix (Fin 3) (Fin 3) ℝ),
    (∀ s : Finset (Fin 3), 0 < (A.submatrix (Subtype.val : s → Fin 3) Subtype.val).det) ∧
    ∃ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.re < 0 := by
  by_contra! all
  have h := isLUB_abs_arg_eigenvalues_pos_principalMinors (show 2 ≤ 3 by decide)
  have bound : Real.pi - Real.pi / (3 : ℕ) ≤ Real.pi / 2 := by
    apply h.2; rintro r ⟨A, hA, z, hz, rfl⟩
    exact abs_arg_le_pi_div_two_iff.mpr (all A hA z hz)
  norm_num at bound; linarith [Real.pi_pos]
