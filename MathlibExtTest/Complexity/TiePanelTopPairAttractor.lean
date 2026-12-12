/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TiePanelTopPairAttractor
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let step := fun s : ℝ × ℝ × ℝ =>
      let A := s.1^2; let B := s.2.1^2; let C := s.2.2^2; let z := 2*(A*B+B*C+A*C)
      (A*(B+C)/z,B*(A+C)/z,C*(A+B)/z)
    let p := fun n : ℕ => step^[n] (4,2,1)
    p 1=(10/21,17/42,5/42) ∧ (p 3).2.2/(p 3).2.1≤32/125 := by
  intro step p
  refine ⟨by norm_num [p,step],?_⟩
  have v := (tie_panel_top_pair_attractor 4 2 1 (by norm_num) (by norm_num) (by norm_num)).1 3
  convert v using 1; norm_num
