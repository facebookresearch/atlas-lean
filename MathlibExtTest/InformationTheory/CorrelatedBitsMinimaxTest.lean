/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CorrelatedBitsMinimaxTest

open InformationTheory Set

-- With mismatch probability one quarter, a mismatch is always accepted and a match
-- is accepted with probability one fifth. The two attainable errors are both two fifths.
example : let f := fun x y : Bool => if x=y then (1/5:ℝ) else 1
    let g := (f true true + f false false)/2
    let o := (f true false + f false true)/2
    (1-(g+o)/2 = 2/5 ∧ (3/4)*g + (1/4)*o = 2/5) ∧
      ∀ u : Bool → Bool → ℝ, (∀ x y,u x y ∈ Icc (0:ℝ) 1) →
        let z := (u true true + u false false)/2
        let t := (u true false + u false true)/2
        2/5 ≤ max (1-(z+t)/2) ((3/4)*z+(1/4)*t) := by
  intro f g o
  refine ⟨by norm_num [g,o,f],?_⟩
  intro u hu z t
  have h := (correlated_bits_minimax_test (d := 1/4) (by norm_num) (by norm_num)).2.2.2.2.1.2
  have b := h ⟨u,hu,rfl⟩
  norm_num at b
  exact le_max_iff.mpr b
