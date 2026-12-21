/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SamplerBooleanRounding
import Mathlib.Tactic

/-! # A strict tail for which a real test is worse than every Boolean test

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §5.3, Proposition 5.30, p. 153, distinguishes Boolean and bounded real scores. The following example concerns the difference between their strict upper-tail counts. -/

open Finset ProbabilityTheory.SamplerBooleanRounding
namespace SamplerBooleanRoundingTest

-- Against a uniform ternary population the two row deviations, multiplied by six,
-- are a+b−2c and 2a−b−c for a test with values (a,b,c).
private def table (x : Bool) : Fin 6 → Fin 3 :=
  if x then ![0,0,0,0,1,2] else ![0,0,0,1,1,1]

private lemma deviations (f : Fin 3 → ℝ) :
    gap table false f = (f 0 + f 1 - 2 * f 2) / 6 ∧
    gap table true f = (2 * f 0 - f 1 - f 2) / 6 := by
  constructor <;> norm_num [gap,table,Fin.sum_univ_succ] <;> ring

-- No indicator makes both rows exceed one sixth. Using a half score on the middle
-- symbol instead gives deviation one quarter in BOTH rows: convex loss and tail count
-- cannot be optimized by the same rounding argument without threshold slack.
example : (∀ b : Fin 3 → Bool, (univ.filter (fun x ↦ (1:ℝ)/6 < gap table x (bit b))).card ≤ 1) ∧
    (let f : Fin 3 → ℝ := ![1,1/2,0]
     (∀ y, f y ∈ Set.Icc 0 1) ∧ (∀ x, gap table x f = 1/4) ∧
       (univ.filter (fun x ↦ (1:ℝ)/6 < gap table x f)).card = 2) := by
  constructor
  · intro b; obtain ⟨a,c⟩ := deviations (bit b)
    rw [card_filter,Fintype.sum_bool,a,c]; unfold bit
    cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num
  · intro f; have H (x : Bool) : gap table x f = 1/4 := by
      cases x
      · rw [(deviations f).1]; norm_num [f]
      · rw [(deviations f).2]; norm_num [f]
    refine ⟨?_,H,?_⟩
    · intro y; fin_cases y <;> norm_num [f,Set.mem_Icc]
    · simp_rw [H]; norm_num

end SamplerBooleanRoundingTest
