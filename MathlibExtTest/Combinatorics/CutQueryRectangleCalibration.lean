/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CutQueryRectangleCalibration
import Mathlib.Tactic

/-! # Sharp error transfer from cuts to rectangles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, pp. 31–32; §4.1.3, Lemma 4.15, pp. 89–90. Vadhan defines cuts and gives a spectral mixing estimate. The comparison of two graph tables from cut-query errors, including its sharp constant, is derived here. -/

open MathlibExt.Combinatorics.CutQueryRectangleCalibration Finset
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (cutCapacity)
namespace CutQueryRectangleCalibrationTest
-- On a triangle the error table has edge weights 3,-1,-1, the difference of two
-- nonnegative graphs on disjoint edges. Every cut error is at most two while the
-- rectangle between 0 and 1 has error three: the factor 3/2 cannot be improved.
private def w (i j : Fin 3) : ℝ := if i=j then 0 else if i=2 ∨ j=2 then -1 else 3
example : rect w {0} {1} = 3 := by norm_num [rect,w]
example : ∀ S : Finset (Fin 3), |cutCapacity w S| ≤ 2 := by
  intro S
  have all : S=∅ ∨ S={0} ∨ S={1} ∨ S={2} ∨ S={0,1} ∨ S={0,2} ∨ S={1,2} ∨ S=univ := by
    revert S; decide +kernel
  have expand (U : Finset (Fin 3)) : cutCapacity w U = ∑ i : Fin 3, ∑ j : Fin 3,
      if i ∈ U ∧ j ∉ U then w i j else 0 := by
    have row (i : Fin 3) : (∑ j, if i ∈ U ∧ j ∉ U then w i j else 0) =
        if i ∈ U then ∑ j ∈ Uᶜ, w i j else 0 := by
      by_cases h : i ∈ U
      · simp only [h,true_and,ite_true]; rw [← sum_filter]; congr 1; ext; simp
      · simp [h]
    simp_rw [row]; rw [← sum_filter,filter_mem_eq_of_subset (subset_univ _)]; rfl
  rw [expand]; rcases all with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num [w,Fin.sum_univ_succ]
end CutQueryRectangleCalibrationTest
