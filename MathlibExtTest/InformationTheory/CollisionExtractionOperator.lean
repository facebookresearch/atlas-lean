/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.CollisionExtractionOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact gain of a rectangular noisy-bit table

There are four input symbols and two output symbols. The second input bit is ignored; the
first is flipped for one out of four seed values. This mixes nontrivially without mapping
every input to uniform. The signed direction constant on both fibers attains the bound.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.4, pp. 204–205, asks about Rényi extraction on bit strings.
The small rectangular example and its sharp gain are computed here. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.CollisionExtractionOperator MathlibExt.Probability.MarkovMixing

namespace CollisionExtractionOperatorTest

/-- **A four-to-two table with sharp squared gain one half.** Under a positive input with
masses $3/8,3/8,1/8,1/8$, output masses are $5/8,3/8$. The output collision excess $1/32$ is
exactly half the input excess $1/16$, and TV is $1/8$. The same ratio is an upper bound for
all centered signed directions, not just this input.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Lemma 4.8, p. 85, relates collision excess to centering; the particular
balanced rectangular table, attained coefficient and TV calculation are supplied here. -/
theorem sharp_rectangular :
    let table := fun (x s : Bool × Bool) ↦ if s.1 && s.2 then !x.1 else x.1
    let p := fun x : Bool × Bool ↦ if x.1 then (1 / 8 : ℝ) else 3 / 8
    push table (unif _) = unif _ ∧
      (∀ f : Bool × Bool → ℝ, ∑ x, f x = 0 → energy (push table f) ≤ (1/2) * energy f) ∧
      (∑ x, p x) = 1 ∧ energy p - 1/4 = 1/16 ∧ energy (push table p) - 1/2 = 1/32 ∧
      tvDist (push table p) (unif _) = 1/8 := by
  intro table p
  have hrow (f : Bool × Bool → ℝ) (y : Bool) : push table f y =
      (f (false, false) + f (false, true)) * (if y then 1/4 else 3/4) +
      (f (true, false) + f (true, true)) * (if y then 3/4 else 1/4) := by
    simp only [push, Fintype.sum_prod_type, Fintype.sum_bool]
    cases y <;> norm_num [table] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext y; cases y <;> norm_num [hrow, unif]
  · intro f hf
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hf
    simp [energy, hrow, Fintype.sum_prod_type]
    nlinarith [sq_nonneg (f (false, false) - f (false, true)),
      sq_nonneg (f (true, false) - f (true, true)),
      congrArg (fun a : ℝ ↦ a^2) hf]
  all_goals norm_num [energy, hrow, p, unif, tvDist_eq_sum_abs_sub_div_two,
    Fintype.sum_prod_type, Fintype.sum_bool]

end CollisionExtractionOperatorTest
