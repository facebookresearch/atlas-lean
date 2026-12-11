/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.UniversalCoinAbstention
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fairness at a single bias versus a universal fixed-block procedure

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.5, p. 170, treats approximate extraction. These examples
illustrate the stronger exact-with-abort requirement for one unknown common bias. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace UniversalCoinAbstentionTest

open MathlibExt.InformationTheory.UniversalCoinAbstention Finset

/-- **Four tosses, three equiprobable outputs.** The type sizes are $1,4,6,4,1$. The rank
rule rejects the two extreme words and one word of each odd weight. Each symbol receives one
word of weight one, two of weight two, and one of weight three. Hence success is $3p(1-p)$:
three quarters at a fair coin and two thirds at bias one third.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.5, p. 170, does not specify a ternary exact-with-abort
rule. The type allocation and finite probabilities are diagnostics supplied here. -/
theorem four_tosses :
    let f := rule 4 3
    (∀ y, cell f 1 y = 1 ∧ cell f 2 y = 2 ∧ cell f 3 y = 1) ∧
      (∀ p : ℝ, p ∈ Set.Icc 0 1 → (∑ w ∈ univ.filter (f · = none), weight 4 p w.card) =
        1 - 3*p*(1-p)) ∧ (∑ y, atom f (1/2) y) = 3/4 ∧ (∑ y, atom f (1/3) y) = 2/3 := by
  intro f
  have fair := (fair_iff f).mpr (fun j _ y z ↦ by dsimp only [f]; rw [cells_rule,cells_rule])
  have h (p : ℝ) (hp : p ∈ Set.Icc 0 1) : (∑ y, atom f p y) = 3*p*(1-p) := by
    have H := (optimal f (by decide) fair).2.2 p hp
    rw [H.2]; norm_num [weight, sum_range_succ, Nat.choose]; ring
  refine ⟨fun y ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩
  · norm_num [f,cells_rule,Nat.choose]
  · rw [abort_mass,h p hp]
  · rw [h _ (by constructor <;> norm_num)]; norm_num
  · rw [h _ (by constructor <;> norm_num)]; norm_num

/-- **A bias-specific coincidence is insufficient.** Returning the single input bit never
aborts and has equal output masses for a fair coin. But the zero-head type is unbalanced, so
no such rule satisfies universal exactness merely because it works at $p=1/2$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.5, p. 170, allows approximate output. This one-bit
diagnostic separates universal conditional fairness from fairness at one parameter. -/
theorem one_toss :
    let f := fun w : Word 1 ↦ some (if 0 ∈ w then (1 : Fin 2) else 0)
    atom f (1/2) 0 = atom f (1/2) 1 ∧
      ¬(∀ p : ℝ, 0 < p → p < 1 → ∀ y z, atom f p y = atom f p z) := by
  intro f; constructor
  · have he : (univ : Finset (Word 1)) = {∅,{0}} := by decide
    simp only [atom, sum_filter, he]; norm_num [f, weight, sum_insert, sum_singleton]
  · rw [fair_iff]; intro H; have h := H 0 (by decide) 0 1
    have a : cell f 0 0 = 1 := by dsimp only [f]; decide
    have b : cell f 0 1 = 0 := by dsimp only [f]; decide
    omega

end UniversalCoinAbstentionTest
