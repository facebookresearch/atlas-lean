/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RankedIntegerPrefixLengths

open InformationTheory Finset Real

-- Both actual encoders remain prefix-free when all but one symbol have zero probability.
example := by
  let p := fun i : Fin 2 => if i=0 then (1:ℝ) else 0
  have h := ranked_integer_prefix_lengths 2 p (by intro i; dsimp [p]; positivity)
    (by simp [p]) (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [p] at *)
  exact And.intro h.2.1 h.2.2.1
