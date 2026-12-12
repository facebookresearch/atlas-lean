/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TypeInformationDefect

open InformationTheory Real Finset

-- The input and output words both read 01, so the empirical channel copies its input.
example := by
  let bit : Fin 2 → Bool := ![false,true]
  let p := fun _ : Bool => (1 : ℝ) / 2
  let W := fun x y : Bool => if x = y then (3 : ℝ) / 4 else 1 / 4
  have h := type_information_defect 2 (by decide) bit bit p W (by norm_num [p])
    (by norm_num [p]) (by intro x y; dsimp [W]; split <;> norm_num)
    (by intro x; cases x <;> norm_num [W])
  have eq := h.2.2 (by
    funext x; cases x <;> norm_num [bit,p,Fin.sum_univ_succ] <;> decide)
  exact eq.2
