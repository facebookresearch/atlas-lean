/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineCountSamplingInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (s t b : ℝ) (p : s ∈ Set.Ioo (0 : ℝ) 1) (pk : 0 < t) (pos : 0 < b) :
    let mass := fun (q k v : ℝ) (j : ℕ) => ((j:ℝ)+v)*q^j*
      ∏ i∈range j,(k+i)/((i:ℝ)+1)
    (∀ j : Fin 4,let i := 2+j.val
      mass s t b (i+1)/mass s t b i=(![35/36,6/7,63/80,20/27] : Fin 4 → ℝ) j) →
      s=1/2 ∧ t=3 ∧ b=4 := by
  intro mass z; apply (affine_count_sampling_inverse 2 s t b (1/2) 3 4 p (by norm_num) pk
    (by norm_num) pos (by norm_num)).1.mp
  intro i; apply (z i).trans; fin_cases i <;> norm_num [Finset.prod_range_succ]
