/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReplicateRiskGapFloor
import Mathlib.Tactic

open InformationTheory

-- With five trials per group, the three-versus-three table attains −3/25.
example : let n : ℝ := 5
    let U := fun x y : ℝ => ((x-y)/n)^2-(x*(n-x)+y*(n-y))/(n^2*(n-1))
    U 3 3= -3/25 ∧ U 2 3> -3/25 := by
  intro n U
  have law := (replicate_risk_gap_floor 5 (by decide)).2.2.1 2 (by decide)
  have e := (law 3 3).2.mpr ⟨rfl,Or.inr (by decide)⟩
  have l := lt_of_le_of_ne (law 2 3).1 (fun h => by have z := ((law 2 3).2.mp h.symm).1; omega)
  exact ⟨by convert e using 1; norm_num [U,n],by convert l using 1; norm_num [U,n]⟩
