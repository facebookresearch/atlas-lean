/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalCapProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Clipping versus discarding an offending conditional distribution

Only one of two equally probable prefixes is bad. Replacing its whole conditional law by
uniform is feasible but suboptimal, while discarding its whole mass is a still looser bound.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.3.2, Lemma 6.31, p. 192, concerns block-source closeness.
The strict finite comparison here is a diagnostic, not a textbook example. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.ConditionalCapProjection MathlibExt.Probability.MarkovMixing

namespace ConditionalCapProjectionTest

/-- **Replacing a whole bad row is strictly more expensive.** Two equally likely rows have
conditional laws $(3/5,2/5,0)$ and uniform on three points. At cap $1/2$, TV to the optimal
fixed-marginal law is $1/20$; making the offending row uniform costs $1/6$. Both repairs are
feasible. The only offending atom is clipped to joint mass $1/4$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.1(3), p. 203, asks for an upper bound after splitting a
source. These two finite costs and the nonuniform optimal row are computed here. -/
theorem strict_improvement :
    let v := fun z : Bool × Fin 3 ↦ if z.1 then (1 / 6 : ℝ)
      else if z.2 = 0 then 3 / 10 else if z.2 = 1 then 1 / 5 else 0
    let whole := fun _ : Bool × Fin 3 ↦ (1 / 6 : ℝ)
    (∑ z, v z) = 1 ∧ Admissible v (1 / 2) whole ∧ Admissible v (1 / 2) (repair v (1 / 2)) ∧
      repair v (1 / 2) (false, 0) = 1 / 4 ∧ tvDist v (repair v (1 / 2)) = 1 / 20 ∧
      tvDist v whole = 1 / 6 ∧ tvDist v (repair v (1 / 2)) < tvDist v whole := by
  intro v whole
  have hr (x : Bool) : row v x = 1 / 2 := by
    cases x <;> norm_num [row, v, Fin.sum_univ_three]
  have hv (z : Bool × Fin 3) : 0 ≤ v z := by
    obtain ⟨x,y⟩ := z; cases x <;> fin_cases y <;> norm_num [v]
  obtain ⟨hw,he,_⟩ := optimal v hv (cap := 1 / 2) (by norm_num) (by norm_num)
  have hs : surplus v (1 / 2) = 1 / 20 := by
    norm_num [surplus, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, hr, v]
  have hd : tvDist v whole = 1 / 6 := by
    norm_num [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_three, v, whole, abs_of_nonpos, abs_of_nonneg]
  refine ⟨?_, ⟨fun _ ↦ by norm_num [whole], ?_, ?_⟩, hw, ?_, he.trans hs, hd, ?_⟩
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, v]
  · intro x; rw [hr]; norm_num [row, whole, Fin.sum_univ_three]
  · intro x y; rw [hr]; norm_num [whole]
  · norm_num [repair, hr, v, Fin.sum_univ_three]
  · rw [he, hs, hd]; norm_num

-- A small cap can be impossible even for the uniform input: three slots of size 0.3 do not fit.
example : ¬∃ w, Admissible (fun _ : Unit × Fin 3 ↦ (1 / 3 : ℝ)) (3 / 10) w := by
  rw [projection _ (fun _ ↦ by norm_num) (by norm_num [Fintype.card_prod])]
  norm_num

end ConditionalCapProjectionTest
