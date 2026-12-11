/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Real

/-- **Information in an observation after conditioning on an event.**
Let $X$ be a finite observation and $E$ an event with positive probability $s$. For each
value of $X$, specify the two nonnegative joint masses for the event occurring or not
occurring; all these masses sum to one. Write $p$ for the prior law of $X$ and $q$ for
its law given $E$. Then the relative entropy in bits, $\sum_x q(x)\log_2(q(x)/p(x))$,
is at most $\log_2(1/s)$. Terms of zero posterior mass count as zero.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Fact 6.3, p. 77, displayed posterior-divergence inequality. -/
theorem conditioned_event_information {X : Type*} [Fintype X] (law :
    {P : X → Bool → ℝ // (∀ x b, 0 ≤ P x b) ∧ (∑ x, (P x true + P x false)) = 1}) :
    let P := law.val
    let s := ∑ x, P x true
    let prior := fun x => P x true + P x false
    let post := fun x => P x true / s
    0 < s → (∑ x, post x * logb 2 (post x/prior x)) ≤ logb 2 (1/s) := by
  intro P s prior post hs
  have non := law.property.1
  have total : ∑ x,post x=1 := by dsimp only [post]; rw [← sum_div]; exact div_self hs.ne'
  have pr x : P x true ≤ prior x := le_add_of_nonneg_right (non x false)
  calc _ ≤ ∑ x, post x * logb 2 (1/s) := by
           apply sum_le_sum; intro x _; by_cases z : P x true=0
           · simp [post,z]
           · have px := lt_of_le_of_ne (non x true) (Ne.symm z)
             have pp := px.trans_le (pr x)
             apply mul_le_mul_of_nonneg_left _ (div_nonneg px.le hs.le)
             apply logb_le_logb_of_le (by norm_num) (div_pos (div_pos px hs) pp)
             change (P x true/s)/prior x ≤ 1/s
             apply (div_le_div_iff₀ pp hs).mpr
             rw [div_mul_cancel₀ _ hs.ne',one_mul]; exact pr x
       _ = _ := by rw [← sum_mul,total,one_mul]

end MathlibExt.Computability.CommunicationComplexity
