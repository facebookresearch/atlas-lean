/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HellingerPosteriorCentroid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open InformationTheory Finset Real

-- Two disjoint point masses with prior (3/4,1/4) lead to a 9/10 optimal forecast,
-- rather than the ordinary posterior predictive mass of 3/4.
example : let π := fun t : Bool => if t then (3/4 : ℝ) else 1/4
    let p := fun t x : Bool => if t = x then (1:ℝ) else 0
    let risk := fun q : Bool → ℝ => ∑ t, π t * ∑ x, (sqrt (p t x)-sqrt (q x))^2
    ∀ q : Bool → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x) = 1 →
      (risk q = 2*(1-sqrt (5/8)) → q true = 9/10) := by
  intro π p risk q hq qn eq
  have h := hellinger_posterior_centroid π p (by intros; dsimp [p]; split <;> norm_num)
    (by intro t; cases t <;> norm_num [p,Fintype.sum_bool])
    (by intro t; cases t <;> norm_num [π]) (by norm_num [π,Fintype.sum_bool])
  let a := fun x => ∑ t, π t * sqrt (p t x)
  have at' : a true = 3/4 := by norm_num [a,π,p,Fintype.sum_bool]
  have af : a false = 1/4 := by norm_num [a,π,p,Fintype.sum_bool]
  have z : (∑ x, (a x)^2) = 5/8 := by rw [Fintype.sum_bool,at',af]; norm_num
  have hyp : 0 < sqrt (∑ x, (a x)^2) := by rw [z]; positivity
  have ha := h hyp
  have same := ((ha.2.2.2 q hq qn).2).mp (eq.trans (by simpa only [←z] using ha.2.2.1.symm))
  change q = fun x => (a x/sqrt (∑ i, (a i)^2))^2 at same
  rw [same]; change (a true / sqrt (∑ i, (a i)^2))^2 = 9/10
  rw [at',z,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5/8)]; norm_num
