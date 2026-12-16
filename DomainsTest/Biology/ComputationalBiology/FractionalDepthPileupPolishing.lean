/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.FractionalDepthPileupPolishing
import Mathlib.Tactic.NormNum

/-! # Tests for two-ended fractional-depth polishing -/

open WantedExt.Biology.FractionalDepthPileupPolishingWanted

-- Both terminal runs have length two, so the surviving interval is [3, 5).
private def atZero (span : ℕ × ℕ) : Alignment :=
  ⟨[.a, .a, .c, .g, .t, .c, .g, .g], fun x => if x = 0 then some span else none⟩

private def deletion := atZero (3, 3)

example : trimmedToken deletion 0 = some [] ∧ trimmedToken deletion 1 = none ∧
    trimmedToken (atZero (3, 5)) 0 = some [.g, .t] ∧
    trimmedToken (atZero (2, 4)) 0 = none ∧ trimmedToken (atZero (4, 6)) 0 = none := by
  decide

-- The trimmed-away second alignment is still in the denominator of the surviving deletion.
example : count [[deletion, atZero (2, 4)]] 0 [] = 1 ∧
    fractionalDepth [[deletion, atZero (2, 4)]] 0 = 1 / 2 := by
  refine ⟨by decide, ?_⟩
  norm_num [fractionalDepth, depthContribution, show trimmedToken deletion 0 = some [] from rfl,
    show trimmedToken (atZero (2, 4)) 0 = none from rfl]

private def splitVote : List (List Alignment) :=
  [[deletion], [deletion], [deletion], [atZero (3, 4)]]

private theorem splitVote_reported : ∀ r ∈ splitVote, 1 ≤ r.length := by simp [splitVote]

private theorem splitVote_depth : fractionalDepth splitVote 0 = 4 := by
  norm_num [fractionalDepth, depthContribution, splitVote,
    show trimmedToken deletion 0 = some [] from rfl,
    show trimmedToken (atZero (3, 4)) 0 = some [.g] from rfl]

-- With three deletions against one G, the deletion replaces the call when G is invalid.
example : polishedCall splitVote 0 (1 / 3) (1 / 2) 1 [.a] = [] := by
  have rule := polishedCall_iff splitVote 0 (1 / 3) (1 / 2) 1 [.a] splitVote_reported
    (by norm_num) (by norm_num) (by decide)
  have hunique := rule.2.2.2.1 (by simp [UniquelyAlignedAt, splitVote]) le_rfl
  have hv : Valid splitVote 0 (1 / 2) 1 [] := by
    norm_num [Valid, splitVote_depth, show count splitVote 0 [] = 3 from rfl]
  refine ((rule.1 []).mpr ⟨hv, fun μ hμ => hunique μ [] hμ hv, by decide, ?_⟩).1
  intro μ hμ hne
  have : μ = [.g] := by
    simpa [show pileup splitVote 0 = [[], [], [], [.g]] from rfl, hne] using hμ
  subst μ
  norm_num [Invalid, splitVote_depth, show count splitVote 0 [.g] = 1 from rfl]

-- The same G count blocks the edit at either endpoint of the closed intermediate band.
example : polishedCall splitVote 0 (1 / 4) (1 / 2) 1 [.a] = [.a] ∧
    polishedCall splitVote 0 (1 / 8) (1 / 4) 1 [.a] = [.a] := by
  have blocked (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) (hcount : lo * 4 ≤ 1) :
      polishedCall splitVote 0 lo hi 1 [.a] = [.a] := by
    have rule := polishedCall_iff splitVote 0 lo hi 1 [.a] splitVote_reported hlo hlt (by decide)
    have veto := rule.2.2.2.2.1 [.g] (by decide)
    rw [splitVote_depth, show count splitVote 0 [.g] = 1 from rfl, Nat.cast_one] at veto
    exact (veto hcount (le_max_right _ _)).2.2
  exact ⟨blocked _ _ (by norm_num) (by norm_num) (by norm_num),
    blocked _ _ (by norm_num) (by norm_num) (by norm_num)⟩
