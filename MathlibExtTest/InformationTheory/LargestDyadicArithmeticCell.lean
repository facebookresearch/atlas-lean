/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LargestDyadicArithmeticCell

open InformationTheory Set MathlibExt.InformationTheory

-- A source with a single certain outcome can use the entire unit interval: no bit is needed.
example : IsPrefixFree (fun _ : Unit => ([] : List Bool)) ∧
    (∑ _i : Unit, (Nat.toBitsBE 0 0).length) = 0 := by
  have h := largest_dyadic_arithmetic_cell (fun _ : Unit => (0:ℝ)) (fun _ => 1)
    (by simp) (by simp) (by simp) (fun _ _ h => (h (Subsingleton.elim ..)).elim) (by simp)
  refine ⟨?_,by simp⟩
  simpa [Real.logb_one,Nat.toBitsBE] using h.2.1
