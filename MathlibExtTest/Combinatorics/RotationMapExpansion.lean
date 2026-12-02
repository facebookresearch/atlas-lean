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

namespace MathlibExt.Combinatorics.RotationMap.ParallelDartsRegression

open scoped BigOperators

/-- Each label crosses to the other vertex. There are two distinct darts per vertex. -/
private def twoEdges : RotationMap Bool Bool where
  rot p := (!p.1, p.2)
  rot_rot := by rintro ⟨b, i⟩; cases b <;> rfl

private theorem walk_apply (f : Bool → ℝ) (b : Bool) :
    twoEdges.normalizedWalk f b = f (!b) := by
  norm_num [normalizedWalk, twoEdges, Fintype.sum_bool]
  ring

private theorem quotient_eq (f : Bool → ℝ) (hm : uniformMean f = 0) (hn : f ≠ 0) :
    twoEdges.walkRayleigh f = -1 := by
  have hrel : f true = -f false := by
    norm_num [uniformMean, Fintype.sum_bool] at hm
    linarith
  have h0 : f false ≠ 0 := by
    intro hz
    apply hn
    funext b
    cases b <;> simp [hrel, hz]
  have hden : uniformInner f f = (f false) ^ 2 := by
    norm_num [uniformInner, Fintype.sum_bool, hrel]
    ring
  have hnum : uniformInner f (twoEdges.normalizedWalk f) = -((f false) ^ 2) := by
    norm_num [uniformInner, Fintype.sum_bool, walk_apply, hrel]
    ring
  rw [walkRayleigh, hnum, hden]
  exact (div_eq_iff (pow_ne_zero 2 h0)).mpr (by ring)

/-- The entire signed Rayleigh spectrum on the mean-zero line is the singleton `{-1}`. -/
example : twoEdges.lambdaTwo = -1 := by
  have hs : {r : ℝ | ∃ f : Bool → ℝ, uniformMean f = 0 ∧ f ≠ 0 ∧ r = twoEdges.walkRayleigh f} =
      {(-1 : ℝ)} := by
    ext r
    constructor
    · rintro ⟨f, hm, hn, rfl⟩
      exact Set.mem_singleton_iff.mpr (quotient_eq f hm hn)
    · intro hr
      have hr' : r = -1 := Set.mem_singleton_iff.mp hr
      subst r
      let f : Bool → ℝ := fun b => if b then -1 else 1
      have hm : uniformMean f = 0 := by norm_num [uniformMean, f, Fintype.sum_bool]
      have hn : f ≠ 0 := by
        intro h
        have hh := congrFun h false
        norm_num [f] at hh
      exact ⟨f, hm, hn, (quotient_eq f hm hn).symm⟩
  have hn : ¬ Fintype.card Bool ≤ 1 := by norm_num
  simp [lambdaTwo, hn, hs]

/-- The boundary of either singleton has both labels, though it has only one neighbor. -/
private theorem singleton_darts (b : Bool) : twoEdges.crossingDarts {b} = 2 := by
  classical
  unfold crossingDarts
  calc
    _ = ({(b, false), (b, true)} : Finset (Bool × Bool)).card := by
      apply congrArg Finset.card
      ext ⟨v, i⟩
      cases b <;> cases v <;> cases i <;> simp [twoEdges]
    _ = 2 := by simp

private theorem singleton_ratio (b : Bool) : twoEdges.cutExpansion {b} = 2 := by
  norm_num [cutExpansion, singleton_darts]

example : twoEdges.cheegerConstant = 2 := by
  classical
  have hne : (smallCuts Bool).Nonempty := smallCuts_nonempty_iff.mpr (by simp)
  rw [twoEdges.cheegerConstant_eq_min hne]
  apply le_antisymm
  · have hm : {false} ∈ smallCuts Bool := (mem_smallCuts _).mpr ⟨by simp, by simp⟩
    calc
      _ ≤ twoEdges.cutExpansion {false} := Finset.inf'_le _ hm
      _ = 2 := singleton_ratio false
  · apply Finset.le_inf'
    intro S hS
    obtain ⟨hn, hc⟩ := (mem_smallCuts S).mp hS
    have hp := Finset.card_pos.mpr hn
    have hc' : 2 * S.card ≤ 2 := by simpa using hc
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    exact le_of_eq (singleton_ratio b).symm

end MathlibExt.Combinatorics.RotationMap.ParallelDartsRegression
