/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowTheLeader

/-! # Tests for follow the leader, be the leader and fictitious play -/

open Finset Matrix
open Cslib.MachineLearning.FollowTheLeader

namespace CSLibExtTest.MachineLearning.FollowTheLeader

/-- The tie-breaking FTL rule is an FTL player. -/
example : IsFTL adversarialLoss (ftlTwo adversarialLoss) := isFTL_ftlTwo _

/-- Ties at the first round: before any loss is observed, both actions are FTL choices. -/
example (loss : ℕ → Fin 2 → ℝ) (i : Fin 2) : IsMinOn (cumLoss loss 0) Set.univ i :=
  isMinOn_univ_iff.2 fun l => by simp [cumLoss]

/-- Exercise: after `10` rounds the tie-breaking FTL player has regret at least `4` against
action `1`. -/
example : 4 ≤ regret adversarialLoss (ftlTwo adversarialLoss) 10 1 := by
  have := (isFTL_ftlTwo adversarialLoss).adversarialLoss_regret_ge 10
  norm_num at this ⊢
  linarith

/-- The lookahead player is the leader: it loses no more than either fixed action. -/
example (T : ℕ) (i : Fin 2) :
    algLoss adversarialLoss (fun t => ftlTwo adversarialLoss (t + 1)) T ≤
      cumLoss adversarialLoss T i :=
  (isFTL_ftlTwo adversarialLoss).isBTL_succ.algLoss_le T i

/-- Negative control: FTL is not BTL on the adversarial sequence. In round `1` FTL plays `1`,
but after round `1` the leader is `0`. -/
example : ¬ IsBTL adversarialLoss (ftlTwo adversarialLoss) := by
  intro hb
  have h1 : ftlTwo adversarialLoss 1 = 1 := ((isFTL_ftlTwo _).adversarialLoss_play 0).1
  have := hb.le 1 0
  rw [h1] at this
  obtain ⟨-, h0', h1'⟩ := cumLoss_adversarialLoss 0
  norm_num at h0' h1'
  rw [h0', h1'] at this
  norm_num at this

/-- Positive rescaling with a round-dependent shift preserves FTL. -/
example : IsFTL (fun t i => 3 * adversarialLoss t i + (t : ℝ)) (ftlTwo adversarialLoss) :=
  (isFTL_smul_add_iff adversarialLoss _ (by norm_num) fun t => (t : ℝ)).2 (isFTL_ftlTwo _)

/-- The FTL regret bound by leader changes. -/
example (T : ℕ) (i : Fin 2) :
    regret adversarialLoss (ftlTwo adversarialLoss) T i ≤
      ∑ t ∈ range T, (adversarialLoss t (ftlTwo adversarialLoss t) -
        adversarialLoss t (ftlTwo adversarialLoss (t + 1))) :=
  (isFTL_ftlTwo _).regret_le_sum_leader_change T i

/-- Matching pennies, row maximizes. -/
noncomputable def mp : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, -1], ![-1, 1]]

/-- Simultaneous fictitious play at round `0`: the profile `(0, 0)` is allowed, since no
previous round is observed and every move ties. -/
example : IsRowFPStep mp (fun _ => 0) (fun _ => 0) 0 ∧ IsColFPStep mp (fun _ => 0) (fun _ => 0) 0 :=
  ⟨fun k => by simp, fun l => by simp⟩

/-- A column player that also looks at the current row move would not play `0` against row `0`:
lookahead is a different recurrence. -/
example : ¬ IsColLookaheadStep mp (fun _ => 0) (fun _ => 0) 0 := by
  intro h
  have := h 1
  simp [mp] at this
  norm_num at this

/-- Fictitious play is FTL for both players. -/
example (row col : ℕ → Fin 2) (h : IsFictitiousPlay mp row col) :
    IsFTL (fun s i => -mp i (col s)) row :=
  ((isFictitiousPlay_iff mp row col).1 h).1

end CSLibExtTest.MachineLearning.FollowTheLeader
