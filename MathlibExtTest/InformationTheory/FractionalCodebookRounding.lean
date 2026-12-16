/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FractionalCodebookRounding

open InformationTheory

-- Unequal budgets: draw two codewords for a fractional assignment of total weight one.
example (W : Bool → PMF Bool) (r : Bool → Bool → ℝ) (hr : ∀ x y, r x y ∈ Set.Icc 0 (1/2:ℝ))
    (hs : ∀ y, ∑ x, r x y ≤ 1) :=
  fractional_codebook_rounding W (fun _ => 1/2) (by intro x; constructor <;> norm_num) 1 le_rfl
    (by norm_num) 2 r hr hs
