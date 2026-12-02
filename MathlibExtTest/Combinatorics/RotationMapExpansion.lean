/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RotationMapExpansion

namespace MathlibExt.Combinatorics.RotationMap.Regression

private def swapGraph : RotationMap Bool Unit where
  rot p := (Bool.not p.1, p.2)
  rot_rot := by rintro ⟨b, u⟩; cases b <;> rfl

private def loopGraph (V : Type*) : RotationMap V Unit where
  rot := id
  rot_rot _ := rfl

private def alternating : Bool → ℝ
  | false => 1
  | true => -1

example : uniformMean alternating = 0 := by
  norm_num [uniformMean, alternating, Fintype.sum_bool]

example : swapGraph.walkRayleigh alternating = -1 := by
  norm_num [walkRayleigh, uniformInner, normalizedWalk, swapGraph, alternating, Fintype.sum_bool]

example : (loopGraph Bool).walkRayleigh alternating = 1 := by
  norm_num [walkRayleigh, uniformInner, normalizedWalk, loopGraph, alternating, Fintype.sum_bool]

private theorem swap_singleton_darts (b : Bool) : swapGraph.crossingDarts {b} = 1 := by
  classical
  unfold crossingDarts
  apply Finset.card_eq_one.mpr
  refine ⟨(b, ()), ?_⟩
  ext ⟨a, u⟩
  cases a <;> cases b <;> cases u <;> simp [swapGraph]

private theorem swap_singleton_ratio (b : Bool) : swapGraph.cutExpansion {b} = 1 := by
  norm_num [cutExpansion, swap_singleton_darts]

example (S : Finset Bool) : (loopGraph Bool).crossingDarts S = 0 := by
  classical
  simp [crossingDarts, loopGraph]

example : swapGraph.cheegerConstant = 1 := by
  classical
  have hne : (smallCuts Bool).Nonempty := smallCuts_nonempty_iff.mpr (by simp)
  rw [swapGraph.cheegerConstant_eq_min hne]
  apply le_antisymm
  · have hm : {false} ∈ smallCuts Bool := (mem_smallCuts _).mpr ⟨by simp, by simp⟩
    calc
      _ ≤ swapGraph.cutExpansion {false} := Finset.inf'_le _ hm
      _ = 1 := swap_singleton_ratio false
  · apply Finset.le_inf'
    intro S hS
    obtain ⟨hn, hc⟩ := (mem_smallCuts S).mp hS
    have hp := Finset.card_pos.mpr hn
    have hc' : 2 * S.card ≤ 2 := by simpa using hc
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    exact le_of_eq (swap_singleton_ratio b).symm

example : (loopGraph Empty).lambdaTwo = 0 ∧ (loopGraph Empty).cheegerConstant = 0 :=
  ⟨(loopGraph Empty).lambdaTwo_of_card_le_one (by simp),
    (loopGraph Empty).cheegerConstant_of_card_le_one (by simp)⟩

example : (loopGraph Unit).lambdaTwo = 0 ∧ (loopGraph Unit).cheegerConstant = 0 :=
  ⟨(loopGraph Unit).lambdaTwo_of_card_le_one (by simp),
    (loopGraph Unit).cheegerConstant_of_card_le_one (by simp)⟩

end MathlibExt.Combinatorics.RotationMap.Regression
