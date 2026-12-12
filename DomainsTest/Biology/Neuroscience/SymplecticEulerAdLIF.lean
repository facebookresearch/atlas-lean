/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.SymplecticEulerAdLIF
import Mathlib.Tactic.NormNum

/-! # Boundary and update-order checks for the symplectic-Euler adLIF step -/

open Domains.Biology.Neuroscience.SymplecticEulerAdLIF Set Filter
open scoped Topology

-- The new voltage is 1/2, giving adaptation 1; the old voltage would give 13/4.
example : (stepMatrix (1 / 2) (1 / 4) 2).mulVec ![2, 1] = ![1 / 2, 1] := by
  rw [stepMatrix_mulVec]
  norm_num

-- Equal decay factors give a repeated positive root at zero coupling and a repeated
-- negative root at coupling eight. These are the zero and Nyquist angles, respectively.
example : (upperMode (1 / 2) (1 / 2) 0).arg = 0 := by
  have h : upperMode (1 / 2) (1 / 2) 0 = ((1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> norm_num [upperMode, halfTrace]
  rw [h, Complex.arg_ofReal_of_nonneg (by norm_num)]

example : (upperMode (1 / 2) (1 / 2) 8).arg = Real.pi := by
  have h : upperMode (1 / 2) (1 / 2) 8 = ((-1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> norm_num [upperMode, halfTrace]
  rw [h, Complex.arg_ofReal_of_neg (by norm_num)]

-- The spectral double root at coupling eight is still stable; nine is the distinct
-- loss-of-stability endpoint, excluded by the strict Jury inequality.
example : ∀ v : Fin 2 → ℝ,
    Tendsto (fun n : ℕ => ((stepMatrix (1 / 2) (1 / 2) 8) ^ n).mulVec v) atTop (𝓝 0) := by
  apply (asymptoticallyStable_iff (α := 1 / 2) (β := 1 / 2)
    (by norm_num [mem_Ioo]) (by norm_num [mem_Ioo]) _).2
  norm_num

example : ¬ ∀ v : Fin 2 → ℝ,
    Tendsto (fun n : ℕ => ((stepMatrix (1 / 2) (1 / 2) 9) ^ n).mulVec v) atTop (𝓝 0) := by
  rw [asymptoticallyStable_iff (α := 1 / 2) (β := 1 / 2)
    (by norm_num [mem_Ioo]) (by norm_num [mem_Ioo])]
  norm_num
