/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SuccessiveDistinctRankDominance
import Mathlib.Tactic

/-! # Rank dominance under successive and rejective sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3, Algorithm 2.24, p. 24. Vadhan samples independent uniform oracle positions. The two weighted distinct-label designs and their comparison are local. -/

namespace SuccessiveDistinctRankDominanceTest
open MathlibExt.Probability.SuccessiveDistinctRankDominance

example : mass (fun i : Fin 3 ↦ (i.val : ℝ) + 1) (fun j : Fin 2 ↦ j.succ) false = 6 := by
  have hs : StrictMono (fun j : Fin 2 ↦ j.succ) := fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h
  norm_num [mass, hs, Fin.prod_univ_two]

end SuccessiveDistinctRankDominanceTest
