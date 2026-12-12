/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BalancedCutCovariances
import Mathlib.Tactic

/-! # Edge correlations in balanced cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan samples vertex sides independently and computes an expected unweighted cut. Here the sides have fixed equal sizes and the second-order calculation is local. -/

open MathlibExt.Combinatorics.BalancedCutCovariances Finset
namespace BalancedCutCovariancesTest
-- On four vertices the three bisections up to complement have crossing vectors on the
-- edges 01,02,23. The first and last are identical; the middle one is negatively correlated.
private def side (s i : Fin 4) : Bool := decide (i=0 ∨ i=s)
private def e (s i j : Fin 4) : ℚ := if side s i = side s j then 0 else 1
example : (∑ s : Fin 3, e s.succ 0 1 * e s.succ 2 3)/3 - (2/3 : ℚ)^2 = 2/9 ∧
    (∑ s : Fin 3, e s.succ 0 1 * e s.succ 0 2)/3 - (2/3 : ℚ)^2 = -1/9 := by
  decide +kernel
example {R : Type*} [Fintype R] (p : R → ℝ) (v : R → Fin 4 → ℝ) (m : ℕ → ℝ)
    (h : Balanced p v m) (hp : ∑ r, p r = 1) : m 2 = -1/3 ∧ m 4 = 1 := by
  have H := moments p v m h hp (by simp); norm_num at H ⊢; exact H
end BalancedCutCovariancesTest
