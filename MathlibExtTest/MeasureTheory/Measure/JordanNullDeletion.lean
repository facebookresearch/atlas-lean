/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.JordanNullDeletion
import Mathlib.Analysis.Convex.Measure

open Set MeasureTheory Metric Bornology JordanNullDeletion

-- Lebl II, Exercise 10.5.5(a,b): only the first conclusion requires K bounded.
example {n : ℕ} {S K : Set (Fin n → ℝ)} (hc : IsClosed K) (hn : volume K = 0) :
    (IsBounded K → IsJordanMeasurable K) ∧ (IsJordanMeasurable S → IsJordanMeasurable (S \ K)) := by
  constructor
  · intro hb
    exact (isJordanMeasurable_iff_volume_closure_eq_zero hb hn).mpr (by rwa [hc.closure_eq])
  · intro hs
    apply (jordan_sdiff_iff hs hn).mpr
    rw [hc.closure_eq]; exact measure_mono_null inter_subset_right hn

-- Part (c): delete the rational grid points of the open unit ball from the closed unit ball.
example : ∃ S T : Set (Fin 1 → ℝ), IsJordanMeasurable S ∧ IsBounded T ∧ volume T = 0 ∧
    ¬ IsJordanMeasurable T ∧ ¬ IsJordanMeasurable (S \ T) := by
  let O := ball (0 : Fin 1 → ℝ) 1
  let S := closedBall (0 : Fin 1 → ℝ) 1
  let q : (Fin 1 → ℚ) → (Fin 1 → ℝ) := Pi.map fun _ => Rat.cast
  let T := O ∩ range q
  have hq : DenseRange q := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hOS : closure O = S := closure_ball _ one_ne_zero
  have hTS : T ⊆ S := inter_subset_left.trans ball_subset_closedBall
  have hd : closure T = S := by
    apply Subset.antisymm (closure_minimal hTS isClosed_closedBall)
    rw [← hOS]; apply closure_minimal _ isClosed_closure
    intro x hx; apply isOpen_ball.inter_closure ⟨hx, hq x⟩
  have hnull : volume T = 0 := ((countable_range q).mono inter_subset_right).measure_zero _
  have hS : IsJordanMeasurable S :=
    ⟨isBounded_closedBall, (convex_closedBall _ _).addHaar_frontier _⟩
  have hpos : 0 < volume S := volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _ zero_lt_one)
  have hb : IsBounded T := hS.1.subset hTS
  refine ⟨S, T, hS, hb, hnull, ?_, ?_⟩
  · rw [isJordanMeasurable_iff_volume_closure_eq_zero hb hnull, hd]; exact hpos.ne'
  · rw [jordan_sdiff_iff hS hnull, hd, inter_self]; exact hpos.ne'

-- A prescribed positive-volume subset, not necessarily all of S, can be the boundary in measure.
example {n : ℕ} [NeZero n] {S C : Set (Fin n → ℝ)} (hs : IsJordanMeasurable S)
    (hc : IsClosed C) (hcs : C ⊆ S) (hpos : 0 < volume C) :
    ∃ T ⊆ C, T.Countable ∧ ¬ IsJordanMeasurable T ∧ volume (frontier (S \ T)) = volume C := by
  obtain ⟨T, hT, hcount, -, hfr, hae⟩ := realize_closed hs hc hcs
  refine ⟨T, hT, hcount, fun hj => hpos.ne' (hfr ▸ hj.2), measure_congr hae⟩

-- A null deletion outside S need not have null closure; only its intersection with S matters.
example {n : ℕ} {S K : Set (Fin n → ℝ)} (hs : IsJordanMeasurable S) (hk : volume K = 0)
    (hd : Disjoint S (closure K)) : IsJordanMeasurable (S \ K) :=
  (jordan_sdiff_iff hs hk).2 (by rw [hd.inter_eq, measure_empty])
