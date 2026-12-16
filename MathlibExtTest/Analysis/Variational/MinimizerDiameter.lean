/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Variational.MinimizerDiameter
import Mathlib.Tactic.Linarith

open Filter Set Topology

namespace MathlibExtTest.Analysis.Variational

open MathlibExt.Analysis.Variational

-- The objective values drift by arbitrary constants, even on the whole real line.
example (a e u : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, |u n| + a n ≤ a n + e n) :
    Tendsto u atTop (𝓝 0) := by
  have hb : IsGLB (range (fun x : ℝ => |x|)) 0 := by
    constructor
    · rintro _ ⟨x, rfl⟩
      exact abs_nonneg x
    · intro z hz
      simpa using hz (mem_range_self (f := fun x : ℝ => |x|) 0)
  have small (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, |x| ≤ 0 + δ → |y| ≤ 0 + δ → dist x y < ε := by
    refine ⟨ε / 3, by linarith, ?_⟩
    intro x y hx hy
    rw [Real.dist_eq]
    linarith [abs_sub x y]
  obtain ⟨p, hp, conv⟩ := (minimizing_sequences_iff_small_sublevels
    continuous_id.abs.lowerSemicontinuous hb).mpr small
  have hp0 : p = 0 := abs_eq_zero.mp hp
  subst p
  apply tendsto_of_vanishing_objective_oscillation (f := fun x : ℝ => |x|)
    (by simp) (by simpa using conv)
    (fun n x => |x| + a n) u he (d := fun _ => 0) tendsto_const_nhds
  · intro n x
    linarith [h n, abs_nonneg x]
  · intro n x y
    linarith

end MathlibExtTest.Analysis.Variational
