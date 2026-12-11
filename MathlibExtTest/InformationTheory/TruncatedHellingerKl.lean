/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TruncatedHellingerKl

open InformationTheory Real Finset

-- With likelihood ratios bounded by four, the entire high-likelihood contribution vanishes.
example {X : Type*} [Fintype X] (p q : X → ℝ) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) (h : ∀ i, p i ≤ 4 * q i) :
    (∑ i, p i * log (p i / q i)) ≤ 4 * log 4 * ∑ i, (√(p i) - √(q i)) ^ 2 := by
  have z := truncated_hellinger_kl p q pp qp pn qn 4 (by norm_num)
  have r : √(4:ℝ)=2 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4), sqrt_nonneg (4:ℝ)]
  norm_num [r,not_lt_of_ge (h _)] at z
  exact z
