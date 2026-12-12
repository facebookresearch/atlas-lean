/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductMomentWeibullTail
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p y : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hy : ∀ i, 0 ≤ y i)
    (mom : ∀ q : ℝ, 2 ≤ q → (∑ i,p i*(y i)^q) ≤ (q-1)^q) :
    (∑ i,p i*(if 1≤y i then 1 else 0)) ≤ (2:ℝ)^2 := by
  have z := product_moment_weibull_tail p y hp hy 2 1 1 (by norm_num) (by norm_num)
    (by norm_num) (fun q hq => by simpa using mom q hq)
  obtain ⟨h,_,_,e⟩ := z
  have a : (1:ℝ)*(1:ℝ)^(2/(2:ℝ))/Real.exp 1≤2 := by
    simp only [Real.one_rpow,one_mul]; apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp (1:ℝ)]
  exact h.trans_eq (by simpa using e a)
