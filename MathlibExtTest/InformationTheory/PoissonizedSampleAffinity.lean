/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonizedSampleAffinity
import Mathlib.Tactic

open InformationTheory Finset Real

-- Even disjoint deterministic marks do not give zero affinity: for rates 1 and 4
-- the empty word alone contributes exp(-5/2).
example : let p := fun b : Bool => if b then (1:ℝ) else 0
    let q := fun b : Bool => if b then (0:ℝ) else 1
    let P := fun (t : ℝ) (v : Bool → ℝ) (n : ℕ) (w : Fin n → Bool) =>
      (exp (-t)*t^n/n.factorial) * ∏ i, v (w i)
    (∑' n : ℕ, ∑ w : Fin n → Bool, sqrt (P 1 p n w * P 4 q n w)) = exp (-5/2) := by
  intro p q P
  have h := poissonized_sample_affinity p q (by intro i; cases i <;> norm_num [p])
    (by intro i; cases i <;> norm_num [q]) 1 4 (by norm_num) (by norm_num)
  have zero : ∑ x, sqrt (p x*q x) = 0 := by norm_num [p,q,Fintype.sum_bool]
  change (∑' n : ℕ, ∑ w : Fin n → Bool, sqrt (P 1 p n w * P 4 q n w)) =
    exp (-(1+4)/2 + sqrt (1*4)*(∑ x, sqrt (p x*q x))) at h
  rw [zero,mul_zero,add_zero] at h
  convert h using 1; norm_num
