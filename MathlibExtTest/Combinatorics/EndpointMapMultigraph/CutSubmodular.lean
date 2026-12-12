/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EndpointMapMultigraph.CutSubmodular
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Instances of submodularity and posimodularity of weighted cuts. -/

open EndpointMapMultigraph

namespace CutSubmodularTest

-- A single edge from `0` to `1`: it lies in the cut of `{0}` and in the cut of `{1}`.
private def end₁ : Unit → Fin 2 := fun _ => 0
private def end₂ : Unit → Fin 2 := fun _ => 1

private theorem cut_zero : cut end₁ end₂ ({0} : Finset (Fin 2)) = Finset.univ := by
  ext e
  simp [end₁, end₂]

private theorem cut_union : cut end₁ end₂ ({0} ∪ {1} : Finset (Fin 2)) = ∅ := by
  ext e
  simp [end₁, end₂]

-- With `A = {0}` and `B = {1}`, the edge counts on the left of submodularity are `0 + 0` and
-- on the right `1 + 1`, so the inequality can be strict.
example : ∑ _e ∈ cut end₁ end₂ ({0} ∪ {1} : Finset (Fin 2)), (1 : ℕ) = 0 := by
  rw [cut_union, Finset.sum_empty]

example : ∑ _e ∈ cut end₁ end₂ ({0} : Finset (Fin 2)), (1 : ℕ) = 1 := by
  rw [cut_zero]
  rfl

-- Both inequalities with real weights on a triangle with a doubled edge.
example (A B : Finset (Fin 3)) :
    ∑ e ∈ cut (![0, 0, 1, 2] : Fin 4 → Fin 3) ![1, 1, 2, 0] (A ∪ B), ![2, 1, 3, 1/2] e +
        ∑ e ∈ cut (![0, 0, 1, 2] : Fin 4 → Fin 3) ![1, 1, 2, 0] (A ∩ B), ![2, 1, 3, 1/2] e ≤
      ∑ e ∈ cut (![0, 0, 1, 2] : Fin 4 → Fin 3) ![1, 1, 2, 0] A, (![2, 1, 3, 1/2] e : ℝ) +
        ∑ e ∈ cut (![0, 0, 1, 2] : Fin 4 → Fin 3) ![1, 1, 2, 0] B, ![2, 1, 3, 1/2] e :=
  sum_cut_union_add_sum_cut_inter_le _ _ (fun e => by fin_cases e <;> norm_num) A B

example (A B : Finset (Fin 3)) :
    ∑ e ∈ cut (![0, 0, 1, 2] : Fin 4 → Fin 3) ![1, 1, 2, 0] (A \ B), ![2, 1, 3, 1/2] e +
        ∑ e ∈ cut (![0, 0, 1, 2] : Fin 4 → Fin 3) ![1, 1, 2, 0] (B \ A), ![2, 1, 3, 1/2] e ≤
      ∑ e ∈ cut (![0, 0, 1, 2] : Fin 4 → Fin 3) ![1, 1, 2, 0] A, (![2, 1, 3, 1/2] e : ℝ) +
        ∑ e ∈ cut (![0, 0, 1, 2] : Fin 4 → Fin 3) ![1, 1, 2, 0] B, ![2, 1, 3, 1/2] e :=
  sum_cut_sdiff_add_sum_cut_sdiff_le _ _ (fun e => by fin_cases e <;> norm_num) A B

end CutSubmodularTest
