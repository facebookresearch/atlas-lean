/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourPoolFiniteHitInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (M L F G : ℝ) (ml : 1<L) (rm : (4:ℝ)<M-L) (pg : 0<G) :
    let S := fun (n k : ℝ) (i : ℕ) => ∏ j∈range i,((n-k-j)/(n-j))
    (∀ i≤3,F+G*S M L (1+i)=(![17/20,11/15,31/48,7/12] : Fin 4 → ℝ) ⟨i%4,by omega⟩) →
      M=10 ∧ L=3 ∧ F=1/2 ∧ G=1/2 := by
  intro S fit
  apply ((four_pool_finite_hit_inverse 1 10 3 (1/2) (1/2) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2.2.2 M L F G ml (by norm_num; exact rm) pg).mp
  intro i hi; have v := fit i hi; interval_cases i <;> norm_num [S,prod_range_succ] at v ⊢ <;> exact v
