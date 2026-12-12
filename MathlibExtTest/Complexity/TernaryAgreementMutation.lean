/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryAgreementMutation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b : ℝ) (pa : 0 < a) (pb : 0 < b) (high : b < a) (tot : a + b + b = 1) :
    let f := fun x : ℝ => (18/35)/3+(1-18/35)*x^2/(a^2+b^2+b^2)
    (f a=a ∧ f b=b) ↔ (a=3/7 ∧ b=2/7) ∨ (a=2/5 ∧ b=3/10) := by
  intro f; constructor
  · rintro ⟨x,y⟩
    have h := (ternary_agreement_mutation a b b (18/35) pa pb pb tot (by norm_num)).1.mp ⟨x,y,y⟩
    have eq : (18/35)*(a/b+1)*(a/b+2)=3*(a/b) := by
      rcases h with h|h|h|h <;> first | exact h.2 | exfalso; exact high.ne' h.1
    field_simp [pb.ne'] at eq
    have fact : (2*a-3*b)*(3*a-4*b)=0 := by linear_combination eq/3
    rcases mul_eq_zero.mp fact with z|z <;> first | left; constructor <;> linarith | right; constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [f]
