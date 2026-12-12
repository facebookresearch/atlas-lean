/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.Numerical.LocalFixedPointIterationOpenSet
import Mathlib.Tactic.NormNum

/-! Regression example: the open-set form applies on the whole real line. -/

open Filter Set MathlibExt.Analysis.Numerical.LocalFixedPointIteration
open scoped Topology

/-- The affine map `y ↦ y / 2 + 1` fixes `2`; the open set is all of `ℝ`, which is not a
bounded interval, and nearby iterates converge to `2`. -/
example : ∃ δ > 0, ∀ x ∈ Icc (2 - δ) (2 + δ),
    Tendsto (fun k : ℕ => ((fun y : ℝ => y / 2 + 1)^[k]) x) atTop (𝓝 2) := by
  have hc : ContDiffOn ℝ 2 (fun y : ℝ => y / 2 + 1) univ := by fun_prop
  have hder : deriv (fun y : ℝ => y / 2 + 1) 2 = 1 / 2 := by
    have h : HasDerivAt (fun y : ℝ => y / 2 + 1) (1 / 2) 2 := by
      simpa using ((hasDerivAt_id (2 : ℝ)).div_const 2).add_const 1
    exact h.deriv
  have hL : |deriv (fun y : ℝ => y / 2 + 1) 2| < 3 / 4 := by
    rw [hder]
    norm_num
  obtain ⟨δ, hδ, -, h⟩ := local_fixedPoint_iteration_of_isOpen isOpen_univ hc (mem_univ 2)
    (by norm_num) hL (by norm_num)
  exact ⟨δ, hδ, fun x hx => (h x hx).2.1⟩
