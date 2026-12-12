/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignScoreOverlapWidths
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let a := fun _ : Bool => (1:ℝ); let b := fun i : Bool => if i then (1:ℝ) else -1
    let F := fun (c : Bool → ℝ) (x : Bool → Bool) => ∑ i,if x i then c i else -c i
    (∑ i,a i*b i)=0 ∧ ¬∀ x y,∃ z,F a z=F a x ∧ F b z=F b y := by
  intro a b F; refine ⟨by norm_num [a,b],?_⟩
  intro full; have z := (sign_score_overlap_widths a b).2.2.mp full
  norm_num [a,b] at z
