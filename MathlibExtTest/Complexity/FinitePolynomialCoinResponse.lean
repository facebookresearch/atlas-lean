/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FinitePolynomialCoinResponse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ n₀,∀ N≥n₀,∃ a : ℕ → ℝ,(∀ j≤N,0<a j ∧ a j<1) ∧
    ∀ x : ℝ,(∑ j∈range (N+1),x^j*(1-x)^(N-j)*(N.choose j:ℝ)*a j)=1/4+x*(1-x) := by
  let c := fun j : ℕ => if j=0 then (1:ℝ)/4 else if j=1 then 1 else -1
  have id x : (∑ r∈range (2+1),c r*x^r)=1/4+x*(1-x) := by simp [c,sum_range_succ]; ring
  obtain ⟨k,hk⟩ := finite_polynomial_coin_response 2 c (fun x h => by
    change (∑ r∈range (2+1),c r*x^r)∈Set.Ioo (0:ℝ) 1
    rw [id]; constructor
    · nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
    · nlinarith only [sq_nonneg (x-1/2)])
  refine ⟨k,?_⟩; intro N le; obtain ⟨a,b,e⟩ := hk N le
  exact ⟨a,fun j hj => (b j hj).1,fun x => (e x).trans (id x)⟩
