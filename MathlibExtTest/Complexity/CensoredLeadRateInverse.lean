/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CensoredLeadRateInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (v : ℝ) (q : Fin 2 → ℝ) (pv : 0<v) (pq : ∀ i,q i∈Set.Ioo (0:ℝ) 1)
    (norm : ∑ i,q i=1) (a : q 0*exp (-(v*(1-q 0)))=exp (-2)/3)
    (b : q 1*exp (-(v*(1-q 1)))=2*exp (-1)/3) : v*q 0=1 ∧ v*q 1=2 := by
  let p : Fin 2 → ℝ := ![1/3,2/3]
  have h := (censored_lead_rate_inverse 3 p (by norm_num)
    (by intro i; fin_cases i <;> constructor <;> norm_num [p]) (by norm_num [p,Fin.sum_univ_succ])).2.2.2.2.2.2
  obtain ⟨rfl,rfl⟩ := (h v q pv pq norm).mp (by
    intro i; fin_cases i
    · norm_num [p]; linarith only [a]
    · norm_num [p]; linarith only [b])
  norm_num [p]
