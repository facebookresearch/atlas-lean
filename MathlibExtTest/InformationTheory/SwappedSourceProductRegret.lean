/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SwappedSourceProductRegret
import Mathlib.Tactic

open InformationTheory Set

-- For biases .6 and .8 the sharp factor 4/3 forces both codes to .6, not to .7.
example (s t : ℝ) (si : s ∈ Ioo (0 : ℝ) 1) (ti : t ∈ Ioo (0 : ℝ) 1) :
    (12/25≤4/3*s*t ∧ 2/25≤4/3*(1-s)*(1-t) ∧ 8/25≤4/3*s*(1-t) ∧
      8/25≤4/3*t*(1-s)) ↔ s=3/5 ∧ t=3/5 := by
  have h := (swapped_source_product_regret (3/5) (4/5) (by norm_num) (by norm_num)
    (by norm_num)).2 s si t ti
  norm_num at h ⊢; exact h
