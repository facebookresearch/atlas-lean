/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryPoissonLagAlias
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Complex

example :
    let k := 2*Real.pi/Real.sqrt 3
    let w : ℂ := (-1+(Real.sqrt 3 : ℂ)*I)/2
    let P := fun (r : ℝ) (z : ℂ) => exp (-r)*∑' n : ℕ,((r:ℂ)*z)^n/(n.factorial:ℂ)
    let F := fun (x y u : ℝ) => P (u*x) w*P (u*y) (star w)
    F k 0 1=F 0 k 1 ∧ F k 0 (Real.sqrt 2)≠F 0 k (Real.sqrt 2) := by
  intro k w P F; have z := ternary_poisson_lag_alias k 0 0 k 1 zero_lt_one
  have pk : 0<k := by dsimp only [k]; positivity
  have eqOne : F k 0 1=F 0 k 1 := z.1.mpr ⟨by ring,1,by dsimp only [k]; field_simp; ring⟩
  refine ⟨eqOne,fun other => ?_⟩
  have irrational : Irrational (Real.sqrt 2/1) := by simpa using irrational_sqrt_two
  have same := (z.2 (Real.sqrt 2) (by positivity) irrational).mp ⟨eqOne,other⟩
  exact pk.ne' same.1
