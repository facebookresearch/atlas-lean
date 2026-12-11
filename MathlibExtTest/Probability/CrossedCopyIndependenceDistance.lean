/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CrossedCopyIndependenceDistance
import Mathlib.Tactic

/-! # Testing independence by crossing two copies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical distance and gives data processing. This crossed-copy experiment, its exact minor deficit and equality criterion are derived here. -/

open MathlibExt.Probability.CrossedCopyIndependenceDistance Finset
namespace CrossedCopyIndependenceDistanceTest
-- A fair bit copied twice has four product-reference cells but only two actual cells.
-- Its variation from independence is one half, with a positive and a negative minor.
private noncomputable def p (i j : Bool) : ℝ := if i=j then 1/2 else 0
example : defect p = 1/2 ∧ minor p false false true true = 1/4 ∧
    minor p false true true false = -1/4 := by norm_num [defect,minor,p,Fintype.sum_bool]
end CrossedCopyIndependenceDistanceTest
