/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SeedRetentionErrorFrontier
import Mathlib.Tactic

/-! # Selective retention of public extractor seeds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169; §6.2.1, Definition 6.16, p. 178. Vadhan defines strong extraction when every seed is disclosed. This exact conditional retention frontier is pointwise for one source, not a single filter promised to work for all sources. -/

open MathlibExt.Probability.SeedRetentionErrorFrontier Finset
namespace SeedRetentionErrorFrontierTest
-- Three equiprobable seeds produce zero, moderate and maximal fair-bit error. Keeping
-- half of all runs can use all of the first seed and half of the second. The retained
-- seed labels are visible; the joint error is 1/12, not the sum before normalization.
private noncomputable def p (s : Fin 3) (y : Bool) : ℝ :=
  if y then (![1/2,3/4,1] : Fin 3 → ℝ) s else (![1/2,1/4,0] : Fin 3 → ℝ) s
private noncomputable def w : Fin 3 → ℝ := ![1/3,1/6,0]
example : (∑ s, w s*localError p (fun _ ↦ 1/2) s)/(1/2) = 1/12 := by
  norm_num [localError,p,w,Fintype.sum_bool,Fin.sum_univ_succ]
end SeedRetentionErrorFrontierTest
