/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SimplexInwardField

/-! # A linear inward field on a two-strategy simplex -/

open Convexity.StdSimplex
open Convexity

example : ∃ x : Unit → StdSimplex ℝ Bool, ∀ b, (x ()).weights b = 1 / 2 := by
  let v (x : Unit → StdSimplex ℝ Bool) (i : Unit) (b : Bool) := 1 / 2 - (x i).weights b
  have hc (i : Unit) (b : Bool) : Continuous fun x => v x i b :=
    continuous_const.sub ((continuous_weights_apply ℝ b).comp (continuous_apply i))
  have hs (x : Unit → StdSimplex ℝ Bool) (i : Unit) : ∑ b, v x i b = 0 := by
    simp only [v, Finset.sum_sub_distrib, (x i).total_of_fintype]
    norm_num
  obtain ⟨x, _, hx⟩ := exists_interior_zero_of_inward v hc hs
    (fun x i b hb => by norm_num [v, hb])
  exact ⟨x, fun b => (sub_eq_zero.mp (hx () b)).symm⟩
