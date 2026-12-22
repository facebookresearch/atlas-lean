/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.WTensorRankGap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

namespace WTensorRankGapTest
open Cslib.Complexity.Algebraic Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

private abbrev Arr := Fin 2 → Fin 2 → Fin 2 → ℝ
private abbrev Term := RankOneTrilinearTerm ℝ (Fin 2) (Fin 2) (Fin 2)

-- A concrete rank-two approximant: t = 1/2 in the difference quotient.
private noncomputable def p : Term := ⟨![2, 1], ![1, 1/2], ![1, 1/2]⟩
private def q : Term := ⟨![-2, 0], ![1, 0], ![1, 0]⟩
private noncomputable def S : Arr := fun i j k ↦ p.eval i j k + q.eval i j k
private lemma feasible : HasTrilinearRankAtMost S 2 :=
  ⟨[p, q], by decide, fun i j k ↦ by simp [S]⟩

-- Three errors of 1/2 and one of 1/4 give squared Frobenius error 13/16,
-- although the maximum absolute entry error is only 1/2.
example : HasTrilinearRankAtMost S 2 ∧
    (∑ i, ∑ j, ∑ k, (S i j k - wTensor i j k) ^ 2) = 13/16 := by
  refine ⟨feasible, ?_⟩
  norm_num [Fin.sum_univ_two, S, p, q, RankOneTrilinearTerm.eval, wTensor]

example : wTensor ∈ closure {T : Arr | HasTrilinearRankAtMost T 2} ∧
    ¬ HasTrilinearRankAtMost wTensor 2 := by
  have h := wTensor_rank_and_border_rank 2
  exact ⟨h.2.mpr le_rfl, fun eq ↦ (by decide : ¬ 3 ≤ 2) (h.1.mp eq)⟩

-- For each positive tolerance there is a strictly better error than that tolerance,
-- but the tensor producing it still has strictly positive error.
example (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Arr, HasTrilinearRankAtMost T 2 ∧
      (Real.sqrt (∑ i, ∑ j, ∑ k, (T i j k - wTensor i j k) ^ 2)) ∈ Set.Ioo 0 ε := by
  let err (T : Arr) := Real.sqrt (∑ i, ∑ j, ∑ k, (T i j k - wTensor i j k) ^ 2)
  obtain ⟨glb, pos⟩ := wTensor_frobenius_infimum_not_attained
  by_contra! no
  apply hε.not_ge; apply glb.2
  rintro _ ⟨T, hT, rfl⟩; change ε ≤ err T
  exact le_of_not_gt (fun lt ↦ no T hT ⟨pos T hT, lt⟩)

end WTensorRankGapTest
