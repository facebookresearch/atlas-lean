/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset

/-- **Exact composite testing risk for constant bits against fair bits.**
Observe a positive number $n$ of bits. Under the null they are independent fair coins; the
alternative consists of the always-zero and always-one sources. Over all randomized tests,
the minimum false-alarm probability plus worst missed-detection probability is $2/2^n$.
Declaring the alternative precisely on the two constant words attains it. In particular one
observation gives risk one despite exponential separation over longer samples.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.2.1, Remark 32.3, p. 613, for the two alternatives and exponential
error decay. The test description repeats the zero word; the alternatives specify the two
constant words. The exact optimum $2/2^n$ over randomized tests is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem composite_constant_bit_test (n : ℕ) (hn : 0 < n) :
    let a := fun _ : Fin n => false
    let b := fun _ : Fin n => true
    let risk := fun T : (Fin n → Bool) → ℝ =>
      (∑ w, T w)/(2:ℝ)^n + max (1-T a) (1-T b)
    let test := fun w => if w=a ∨ w=b then (1:ℝ) else 0
    (∀ w, test w ∈ Set.Icc (0:ℝ) 1) ∧ risk test = 2/(2:ℝ)^n ∧
      ∀ T, (∀ w, T w ∈ Set.Icc (0:ℝ) 1) → risk test ≤ risk T := by
  classical
  intro a b risk test
  have ne : a ≠ b := by intro h; have hh := congrFun h (⟨0,hn⟩ : Fin n); contradiction
  have denom : 0 < (2:ℝ)^n := by positivity
  have two : (2:ℝ) ≤ 2^n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
  have ts w : test w = (if w=a then 1 else 0)+(if w=b then 1 else 0) := by
    by_cases x : w=a <;> by_cases y : w=b <;> simp_all [test]
  have val : risk test = 2/(2:ℝ)^n := by
    dsimp only [risk]; rw [sum_congr rfl (fun w _ => ts w),sum_add_distrib]; simp [test]; ring
  refine ⟨fun w => by dsimp only [test]; split <;> norm_num,val,?_⟩; intro T ht
  have mass : T a+T b ≤ ∑ w, T w := by
    calc _ = ∑ w ∈ ({a,b} : Finset _), T w := by simp [ne]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => (ht w).1)
  let m := max (1-T a) (1-T b)
  have m0 : 0 ≤ m := (sub_nonneg.mpr (ht a).2).trans (le_max_left _ _)
  have both : (1-T a)+(1-T b) ≤ 2*m := by
    linarith [le_max_left (1-T a) (1-T b),le_max_right (1-T a) (1-T b)]
  rw [val]; change 2/(2:ℝ)^n ≤ (∑ w, T w)/2^n + m
  have e : (∑ w, T w)/2^n + m = ((∑ w, T w)+m*2^n)/2^n := by field_simp
  rw [e,div_le_div_iff_of_pos_right denom]; nlinarith [mul_le_mul_of_nonneg_right two m0]

end InformationTheory
