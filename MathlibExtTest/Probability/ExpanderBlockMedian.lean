/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExpanderBlockMedian
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Zero slopes and repeated block seeds

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1)–(2), p. 123; the binary-field blocks and repeated-seed trajectory below are diagnostics here, not examples given in the exercise.
-/

open Finset ProbabilityTheory.ExpanderBlocks MathlibExt.Probability.MedianOfMeans
private abbrev F := ZMod 2
private def labels : Fin 2 ↪ F := Function.Embedding.refl _
private noncomputable def f (x : F) : ℝ := if x = 0 then 0 else 1
private lemma forms : block labels f (0,0) = 0 ∧ block labels f (1,0) = 1/2 := by
  norm_num [block, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, sample, f,
    show labels 0 = 0 from rfl, show labels 1 = 1 from rfl]
-- A path can return to its first seed. Its estimates are (1/2,0,1/2), not three fresh draws.
example : estimate labels f ![(1,0),(0,0),(1,0)] = 1/2 := by
  have H := sampleMedian_mem_Icc (fun i ↦ block labels f (![(1,0),(0,0),(1,0)] i))
    (a := 1/2) (b := 1/2) (by
      have eq : (univ.filter fun i : Fin 3 ↦ block labels f (![(1,0),(0,0),(1,0)] i) ∉
          Set.Icc (1/2:ℝ) (1/2)) = {1} := by ext i; fin_cases i <;> norm_num [forms.1, forms.2]
      rw [eq]; decide)
  exact le_antisymm H.2 H.1
