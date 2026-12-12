/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HarmonicPosteriorRefinement
import Mathlib.Tactic

open Finset InformationTheory

-- A fair signal reverses the odds of two symbols. The cost of using the pooled
-- act rather than the two signal-specific acts is strictly positive.
example : let a := fun s i : Bool => if s = i then (4/3 : ℝ) else 4
    let p := fun _ : Bool => (1/2 : ℝ)
    let b := fun i => ∑ s, p s * a s i
    let act := fun (v : Bool → ℝ) i => (v i)⁻¹ / (∑ j, (v j)⁻¹)
    let risk := fun (v x : Bool → ℝ) => (∑ i, v i * (x i)^2) - 1
    0 < risk b (act b) - (∑ s, p s * risk (a s) (act (a s))) := by
  intro a p b act risk
  have h := harmonic_posterior_refinement p a (by intros; norm_num [p])
    (by intro s i; dsimp [a]; split <;> norm_num) (by norm_num [p])
  apply lt_of_le_of_ne h.2.2.1
  intro z
  have e := congrFun (h.2.2.2.mp z.symm true) true
  norm_num [p,a] at e
