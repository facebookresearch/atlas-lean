/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledAssociationBoundary
import Mathlib.Tactic

/-!
# Characterize full-support pooling at the boundary of positive association

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance formula preceding Lemma 3.27, p. 68.
-/

namespace PooledAssociationBoundaryTest
open Finset

private def a : Fin 3 → ℚ := ![-1, -2, 1]
private def s : Fin 3 → ℚ := ![1, 2, 1]
private def w : Fin 3 → ℚ := ![1/3, 1/9, 5/9]
private def pooled (p : Fin 3 → ℚ) :=
  (∑ i, p i * (s i ^ 2 + a i * (-a i))) - (∑ i, p i * a i) * (∑ i, p i * (-a i))

-- The first two means lie below zero, with different local covariance scales.
-- Changing only the pooling weights leaves the same pairwise contacts but loses equality.
example : (∀ i j, 0 ≤ (s i + s j)^2 - (a i - a j)^2) ∧
    pooled w = 0 ∧ pooled (fun _ ↦ 1/3) = 4/9 := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [a, s]
  · norm_num [pooled, w, s, a, Fin.sum_univ_succ]

end PooledAssociationBoundaryTest
