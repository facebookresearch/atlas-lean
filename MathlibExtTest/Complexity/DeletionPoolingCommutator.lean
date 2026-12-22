/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DeletionPoolingCommutator
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i)
    (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) (n : 3 ≤ Fintype.card I) (ne : p ≠ q) :
    ∃ k i,i≠k ∧ ((1/2:ℝ)*p i+(1-1/2)*q i)/(1-((1/2)*p k+(1-1/2)*q k)) ≠
      (1/2)*(p i/(1-p k))+(1-1/2)*(q i/(1-q k)) := by
  have test := (deletion_pooling_commutator p q pp pq sp sq n (1/2) (by constructor <;> norm_num)).2.2.2
  by_contra! all; apply ne; exact test.mp (fun k i h => all k i h)
