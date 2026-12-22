/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExcessMomentRatioLaw
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compute the excess moments from the losses themselves. The mass at loss two
-- vanishes; convexity of the reconstructed integrated tail need not be strict.
example :
    let P := (![1/4,0,3/4] : Fin 3 → ℚ)
    let excess := fun (i : Fin 3) (k : ℕ) => ((3-i.val-k : ℕ) : ℚ)
    let ratio := fun k => (∑ i,P i*(excess i k)^2)/(∑ i,P i*excess i k)
    let a := fun k : ℕ => if k=0 then (1:ℚ) else if k=1 then
      (ratio 2+1)/(ratio 1-1) else ((ratio 2+1)/(ratio 1-1))*((ratio 1+1)/(ratio 0-1))
    ratio 2=1 ∧ ratio 1=2 ∧ ratio 0=2 ∧ (a 1-2*a 0)=0 ∧ (a 2-2*a 1+a 0)/(a 2-a 1)=3/4 := by
  intro P excess ratio a; norm_num [P,excess,ratio,a,Fin.sum_univ_three]

-- All three proposed readings are individually in range, but the adjacent triple
-- would require negative mass on the smallest loss.
example :
    let R := fun j : ℕ => if j=0 then (1:ℝ) else if j=1 then 3/2 else 29/10
    let S := fun (u : ℕ → ℝ) i => ∑ j∈range (i+1),u j
    let A := fun u => S (S u); let B := fun u i => 2*S (A u) i-A u i
    ¬∃ p,0<p 0 ∧ (∀ j≤2,0≤p j) ∧ S p 2=1 ∧ ∀ j≤2,B p j=R j*A p j := by
  intro R S A B h; have e := (excess_moment_ratio_law 2 R (by norm_num [R]) (by
    intro i hi; interval_cases i <;> norm_num [R])).1.mp h
  have impossible := e.2 0 (by norm_num); norm_num [R] at impossible
