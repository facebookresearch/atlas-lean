/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.ExceptionalBallRadii
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Instances.Nat

/-! # Open and closed balls in the usual metrics and with prescribed exceptional radii -/

open Set Metric Topology TopologicalSpace

namespace ExceptionalBallRadiiTest

-- Lebl I v6.3, §7.2, Exercise 7.2.13(a), p. 272: both the open ball and its closure
-- are contained in the closed ball. Neither result needs a new public wrapper.
example {X : Type*} [MetricSpace X] (c : X) {r : ℝ} (_hr : 0 < r) :
    ball c r ⊆ closedBall c r ∧ closure (ball c r) ⊆ closedBall c r :=
  ⟨ball_subset_closedBall, closure_ball_subset_closedBall⟩

-- Part (b): the unit ball about 1 in ℕ is a closed singleton; the closed unit ball contains 2.
example : ball (1 : ℕ) 1 ⊂ closedBall 1 1 ∧ closure (ball (1 : ℕ) 1) ⊂ closedBall 1 1 := by
  have hb : ball (1 : ℕ) 1 = {1} := by
    ext n
    constructor
    · intro hn; by_contra he
      exact (Nat.pairwise_one_le_dist he).not_gt (mem_ball.mp hn)
    · rintro rfl; exact mem_ball_self zero_lt_one
  have hstrict : ball (1 : ℕ) 1 ⊂ closedBall 1 1 := by
    apply (ssubset_iff_of_subset ball_subset_closedBall).mpr
    refine ⟨2, mem_closedBall.mpr (by norm_num [Nat.dist_eq]), ?_⟩
    rw [hb]; decide
  exact ⟨hstrict, by simpa [hb] using hstrict⟩

-- In the usual real line every positive radius works, but at zero the two sets differ.
example (c : ℝ) : {r : ℝ | 0 < r ∧ closure (ball c r) ≠ closedBall c r} = ∅ ∧
    closure (ball c 0) ≠ closedBall c 0 := by
  refine ⟨eq_empty_iff_forall_notMem.mpr (fun r h ↦ h.2 (closure_ball c h.1.ne')), ?_⟩
  simp

-- At an isolated natural-number point, distance to the center can have a positive local minimum.
example : IsLocalMin (fun n : ℕ ↦ dist n 1) 2 := by
  apply ((mem_closedBall_sdiff_closure_ball_iff (1 : ℕ) 2 1).mp ?_).2
  refine ⟨mem_closedBall.mpr (by norm_num [Nat.dist_eq]), ?_⟩
  rw [IsClosed.closure_eq (isClosed_discrete _)]
  norm_num [mem_ball, Nat.dist_eq]

-- Positive rationals, though dense in the positive half-line, are an admissible exceptional set.
example : let D := range (Rat.cast : ℚ → ℝ) ∩ Ioi 0
          ∃ (X : Type) (d : MetricSpace X), letI := d
            CompleteSpace X ∧ SeparableSpace X ∧ IsUltrametricDist X ∧
              ∃ c : X, D = {r : ℝ | 0 < r ∧ closure (ball c r) ≠ closedBall c r} := by
  apply (exists_ultrametric_exceptional_ball_radii_iff _).mp
  exact ⟨(countable_range (Rat.cast : ℚ → ℝ)).mono inter_subset_left, inter_subset_right⟩

-- Including zero is impossible even for a finite prescribed set, since the criterion counts
-- only positive radii.
example : ¬ ∃ (X : Type) (d : MetricSpace X), letI := d
    CompleteSpace X ∧ SeparableSpace X ∧ IsUltrametricDist X ∧
      ∃ c : X, ({0} : Set ℝ) = {r : ℝ | 0 < r ∧ closure (ball c r) ≠ closedBall c r} := by
  intro h
  have hs := ((exists_ultrametric_exceptional_ball_radii_iff _).mpr h).2
  exact (lt_irrefl (0 : ℝ)) (hs (mem_singleton _))

end ExceptionalBallRadiiTest
