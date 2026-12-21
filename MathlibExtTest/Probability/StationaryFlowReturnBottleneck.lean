/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StationaryFlowReturnBottleneck
import Mathlib.Tactic

/-! # Return bottlenecks in stationary flows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition rows and stationary laws, pp. 35–37; §4.1.3, edge boundaries, pp. 88–89. Vadhan describes stationary walks and edge expansion. This quantitative directed return-path certificate is derived from circulation balance, not a spectral expansion hypothesis. -/

open MathlibExt.Probability.StationaryFlowReturnBottleneck Finset
namespace StationaryFlowReturnBottleneckTest
-- A three-cycle has only one positive route back from 1 to 0; it goes through 2.
-- Each positive edge has mass one, so the return bottleneck can be one here.
private def F (i j : Fin 3) : ℝ := if j=i+1 then 1 else 0
example : Relation.ReflTransGen (fun i j ↦ 1 ≤ F i j) 1 0 := by
  apply Relation.ReflTransGen.tail (b := (2 : Fin 3))
  · exact Relation.ReflTransGen.single (by norm_num [F])
  · norm_num [F]
-- Applying `returnPath` at threshold 1/2: every cut separating 1 from 0 attains equality.
example : Relation.ReflTransGen (fun i j ↦ 1 / 2 ≤ F i j) 1 0 := by
  refine returnPath F ?_ ?_ 0 1 (1 / 2) ?_
  · intro i j; unfold F; split_ifs <;> norm_num
  · intro i; fin_cases i <;> simp only [F, Fin.sum_univ_three] <;> norm_num [Fin.ext_iff]
  · intro S h1 h0
    have hF : F 0 1 = 1 := by norm_num [F]
    rw [hF, Finset.card_compl, Fintype.card_fin]
    have hc : S.card ≤ 2 := by
      have : S ⊆ Finset.univ.erase 0 := fun x hx => Finset.mem_erase.mpr
        ⟨fun e => h0 (e ▸ hx), Finset.mem_univ x⟩
      simpa using Finset.card_le_card this
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨1, h1⟩
    interval_cases h : S.card <;> norm_num
end StationaryFlowReturnBottleneckTest
