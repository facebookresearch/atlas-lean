/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.MayMajority
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace MathlibExtTest.GameTheory.SocialChoice.MayMajority

open MathlibExt.GameTheory.SocialChoice
open scoped BigOperators

local notation "Vote" => Set.Icc (-1 : ℤ) 1

private def against : Vote := ⟨-1, by decide⟩
private def indifferent : Vote := ⟨0, by decide⟩
private def favor : Vote := ⟨1, by decide⟩

private def majority {Voter : Type*} [Fintype Voter] (p : Voter → Vote) : Vote :=
  ⟨Int.sign (∑ i, (p i : ℤ)), by
    rcases Int.sign_trichotomy (∑ i, (p i : ℤ)) with h | h | h <;> simp [h]⟩

private def winning : Fin 3 → Vote := ![favor, indifferent, favor]
private def tied : Fin 3 → Vote := ![against, indifferent, favor]
private def raised : Fin 3 → Vote := ![indifferent, favor, favor]

-- All three outcomes, including a tie with an indifferent voter and the empty electorate.
example : (majority winning : ℤ) = 1 := by decide
example : (majority tied : ℤ) = 0 := by decide
example : (majority ![against, indifferent, against] : ℤ) = -1 := by decide
example : (majority (fun i : Fin 0 => Fin.elim0 i) : ℤ) = 0 := by decide

-- Anonymity for a transposition that really moves a favorable vote.
example : majority (winning ∘ Equiv.swap 0 1) = majority winning := by decide

-- Neutrality on a profile with both a favorable vote and an indifferent vote.
example : (majority (fun i =>
    ⟨-(winning i : ℤ), Int.neg_le_neg (winning i).2.2,
      by simpa only [Int.neg_neg] using Int.neg_le_neg (winning i).2.1⟩) : ℤ) =
    -(majority winning : ℤ) := by decide

-- A tie becomes a win after two simultaneous increases; no other vote changes.
example :
    (majority tied : ℤ) = 0 ∧ (majority raised : ℤ) = 1 ∧
      (∀ i, (tied i : ℤ) ≤ (raised i : ℤ)) ∧
      (tied 0 : ℤ) < (raised 0 : ℤ) ∧ (tied 1 : ℤ) < (raised 1 : ℤ) := by decide

-- Starting from a win, a single strict increase also returns a win.
example :
    0 < (majority winning : ℤ) ∧ (majority (fun _ : Fin 3 => favor) : ℤ) = 1 ∧
      (∀ i, (winning i : ℤ) ≤ (favor : ℤ)) ∧ (winning 1 : ℤ) < (favor : ℤ) := by decide

-- Client: apply the characterization to a three-voter signed-sum rule.
example : (majority raised : ℤ) = 1 := by
  have h := (may_majority_iff (majority (Voter := Fin 3))).mpr (fun _ => rfl)
  exact h.2.2 tied raised (by decide) (by decide) ⟨0, by decide⟩

end MathlibExtTest.GameTheory.SocialChoice.MayMajority
