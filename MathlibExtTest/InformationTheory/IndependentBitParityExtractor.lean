/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.IndependentBitParityExtractor
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Unequal biases, unused input and a dependent counterexample

A five-bit input splits into two blocks of two with a discarded suffix of one. The first
block has negative signed bias; the second has positive signed bias. Compare with using
one fair bit twice, where the product law does not apply.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace IndependentBitParityExtractorTest

open Finset MathlibExt.InformationTheory.IndependentBitParityExtractor
open MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing (tvDist)

/-- **Two genuinely different biased output bits.**
Take independent bits with one-probabilities $(1/4,3/4,1/3,1/4,t)$ for any $0\le t\le1$.
The first two parities have individual one-probabilities $5/8$ and $5/12$. Their joint
one-one event has probability $25/96$, regardless of the fifth input probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; independent bits need not be identically distributed; the
five-input example with output masses 5/8, 5/12 and joint one-one mass 25/96 is computed here.
-/
theorem unequal (t : ℝ) : let p := ![(1/4 : ℝ),3/4,1/3,1/4,t]
    (∑ y, if y (0 : Fin 2) = true then output 5 2 p y else 0) = 5/8 ∧
    (∑ y, if y (1 : Fin 2) = true then output 5 2 p y else 0) = 5/12 ∧
      output 5 2 p (fun _ ↦ true) = 25/96 := by
  intro p
  rw [marginal 5 2 p 0 true, marginal 5 2 p 1 true, joint, productMass]
  have h (i j : Fin 2) : index 5 2 i j = ![![(0 : Fin 5),1],![2,3]] i j := by
    revert i j; decide +kernel
  have hb (i : Fin 2) : (∏ j : Fin (5 / 2), (1 - 2*p (index 5 2 i j))) =
      ![(-1/4 : ℝ),1/6] i := by
    change (∏ j : Fin 2, (1 - 2*p (index 5 2 i j))) = _
    fin_cases i <;> norm_num [Fin.prod_univ_two, h, p]
  simp_rw [hb]; norm_num [Fin.prod_univ_two, coin]

-- With a common fair seed for both inputs, the two marginals are fair but parity is always zero.
example : (∀ i : Fin 2, (∑ s : Bool, if (fun _ : Fin 2 ↦ s) i then (1/2 : ℝ) else 0) = 1/2) ∧
    (∑ s : Bool, if (extract 2 1 (fun _ ↦ s) 0) then (1/2 : ℝ) else 0) = 0 := by
  constructor
  · intro i; norm_num [Fintype.sum_bool]
  · rw [Fintype.sum_bool]; change (0 : ℝ) + 0 = 0; ring

-- A nonempty block with fair input has exactly zero joint statistical distance to uniform.
example : tvDist (output 5 2 (fun _ ↦ 1/2)) (fun _ ↦ (1/2 : ℝ)^2) = 0 := by
  have h := (extractor_bound 5 2 (fun _ ↦ 1/2) (δ := 1/2) (by norm_num) le_rfl
    (fun _ ↦ by constructor <;> norm_num)).2.2
  refine le_antisymm (h.trans_eq (by norm_num)) ?_
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  exact div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

-- Too many output bits: each block is empty; all three outputs are deterministically false.
example (x : Fin 2 → Bool) : extract 2 3 x = fun _ ↦ false := rfl

end IndependentBitParityExtractorTest
