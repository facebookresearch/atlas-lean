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

-- With mismatch probability zero (`d = 0`), the test accepting both mismatches
-- and accepting `(true, true)` with probability 2/3 and `(false, false)` never is not constant
-- on the diagonal, yet both of its error probabilities are 1/3 and it is minimax.
example :
    let f := fun x y : Bool => if x = y then (if x then (2 / 3 : ℝ) else 0) else 1
    (∑ x, ∑ y, (1 / 4 : ℝ) * (1 - f x y)) = 1 / 3 ∧
      (∑ x, ∑ y, (if x = y then (1 - 0 : ℝ) / 2 else 0 / 2) * f x y) = 1 / 3 ∧
      max (1 - ((f true true + f false false) / 2 + (f true false + f false true) / 2) / 2)
        ((1 - 0) * ((f true true + f false false) / 2) +
          0 * ((f true false + f false true) / 2)) = 1 / (3 - 2 * 0) := by
  intro f
  have he := correlated_bits_errors 0 f
  have hm := (correlated_bits_minimax_test (d := 0) le_rfl (by norm_num)).2.2.2.2.2 f
    (fun x y => by cases x <;> cases y <;> norm_num [f])
  refine ⟨he.2.2.2.2.2.1.trans (by norm_num [f]), he.2.2.2.2.2.2.trans (by norm_num [f]), ?_⟩
  exact hm.mpr ⟨by simp [f], by simp [f], by norm_num [f]⟩
