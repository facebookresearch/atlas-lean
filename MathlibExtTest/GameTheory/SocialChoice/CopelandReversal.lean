/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CopelandReversal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.SocialChoice.CopelandReversal

open MathlibExt.GameTheory.SocialChoice ArrowWanted CopelandReversal Finset

-- Counting only wins preserves a strict comparison in the wrong direction under reversal.
-- In contrast, half-credit ties all four names in this example, and wins minus losses is zero.
example : score 0 sixBallots 3 < score 0 sixBallots 0 ∧
    score 0 (reverse sixBallots) 3 < score 0 (reverse sixBallots) 0 ∧
    ∀ a, score (1 / 2) sixBallots a = 3 / 2 ∧ copelandScore sixBallots a = 0 := by
  have ha := witness_scores 0 0; have hd := witness_scores 0 3
  norm_num at ha hd
  refine ⟨by linarith [ha.1, hd.1], by linarith [ha.2, hd.2], fun a => ?_⟩
  have s := (witness_scores (1 / 2) a).1
  have eq : score (1 / 2) sixBallots a = 3 / 2 := by split at s <;> linarith
  have h := half_eq_signed sixBallots a
  rw [eq, Fintype.card_fin] at h
  exact ⟨eq, by exact_mod_cast (show (copelandScore sixBallots a : ℝ) = 0 by linarith)⟩

-- Two ballots ABC and ACB: the last pair ties; A ties nobody. Equal tie counts are sufficient
-- but not necessary on a particular profile. The win-only ranking still reverses here.
private def pos (v : Bool) (a : Fin 3) : Fin 3 := if v then Equiv.swap 1 2 a else a
private def twoBallots : Profile (Fin 3) Bool := fun v =>
  ⟨fun a b => pos v a < pos v b, fun _ => lt_irrefl _, fun h k => h.trans k,
    fun ne => lt_or_gt_of_ne (fun e => ne ((show ∀ v, Function.Injective (pos v) by decide) v e))⟩

private lemma margin (a b : Fin 3) : netPreference twoBallots a b =
    ![![0, 2, 2], ![-2, 0, 0], ![-2, 0, 0]] a b := by
  let n (x y : Fin 3) := (univ.filter fun i : Bool => pos i x < pos i y).card
  have eq : netPreference twoBallots a b = (n a b : ℤ) - n b a := by
    unfold netPreference; dsimp only [n, twoBallots, ArrowWanted.StrictTotalOrder.lt]; congr
  rw [eq]; clear eq; revert a b; decide

private lemma rev_margin (a b : Fin 3) : netPreference (reverse twoBallots) a b =
    netPreference twoBallots b a := by
  unfold netPreference; simp only [reverse, ArrowWanted.StrictTotalOrder.lt]; congr

example : ties twoBallots 0 = 0 ∧ ties twoBallots 1 = 1 ∧ ∀ a b,
    score 0 (reverse twoBallots) a ≤ score 0 (reverse twoBallots) b ↔
      score 0 twoBallots b ≤ score 0 twoBallots a := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ties; simp only [margin]; decide
  · unfold ties; simp only [margin]; decide
  · intro a b; fin_cases a <;> fin_cases b <;>
      norm_num [score_eq_sum, rev_margin, margin] <;> decide

-- A tied majority contest isn't a tie on an individual strict ballot; odd profiles never
-- have the former. This applies to every strict profile, not just an enumerated witness.
example (P : Profile (Fin 6) (Fin 5)) (a b : Fin 6) :
    score 0 (reverse P) a ≤ score 0 (reverse P) b ↔ score 0 P b ≤ score 0 P a :=
  odd_win_reversal P (by decide) a b

end MathlibExtTest.GameTheory.SocialChoice.CopelandReversal
