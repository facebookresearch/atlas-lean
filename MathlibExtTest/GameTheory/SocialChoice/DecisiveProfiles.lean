/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DecisiveProfiles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace MathlibExtTest.GameTheory.SocialChoice.DecisiveProfiles

open MathlibExt.GameTheory.SocialChoice ArrowWanted DecisiveProfiles

private def ref : StrictTotalOrder (Fin 3) :=
  ⟨(· < ·), lt_irrefl, fun h g => lt_trans h g, fun ne => lt_or_gt_of_ne ne⟩

private theorem three : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide

private def groups (j : Fin 2) : Set (Fin 4) :=
  if j = 0 then {1, 3} else {2, 3}

-- Voter 2 is outside the first group and inside the second. Its two full ballots place
-- candidate 1 last, then first. Both still put candidate 0 before candidate 2.
example : let p := splitProfile ref 1 (groups 0); let q := splitProfile ref 1 (groups 1)
    (p 2).lt 2 1 ∧ (q 2).lt 1 2 ∧ (p 2).lt 0 2 ∧ (q 2).lt 0 2 := by
  simp [splitProfile, ArrowWanted.StrictTotalOrder.lt, ref, groups]

-- Two chosen coalitions give four different answer strings for the four projection rules.
-- The decoder whose existence is asserted here works for *every* rule satisfying both axioms.
example : ∃ decode : (Fin 2 → Bool) → Fin 4, ∀ F : SocialWelfareFunction (Fin 3) (Fin 4),
    IsPareto F → IsIIA F → IsDictator F (decode (fun j => observation F ref 1 0 (groups j))) := by
  apply (identifies_iff three ref (by decide : (1 : Fin 3) ≠ 0) groups).mpr
  intro v w h
  have h₀ := congrFun h 0; have h₁ := congrFun h 1
  fin_cases v <;> fin_cases w <;> simp [groups] at *

-- One observation cannot identify the voter out of four, regardless of which split is used.
example : ¬ ∃ (S : Fin 1 → Set (Fin 4)) (decode : (Fin 1 → Bool) → Fin 4),
    ∀ F : SocialWelfareFunction (Fin 3) (Fin 4), IsPareto F → IsIIA F →
      IsDictator F (decode (fun j => observation F ref 1 0 (S j))) := by
  rw [observation_bound three ref (by decide : (1 : Fin 3) ≠ 0)]; decide

-- Repeating the same split twice still cannot separate voters, despite the two-bit budget.
example : ¬ ∃ decode : (Fin 2 → Bool) → Fin 4, ∀ F : SocialWelfareFunction (Fin 3) (Fin 4),
    IsPareto F → IsIIA F → IsDictator F (decode (fun _ => observation F ref 1 0 (groups 0))) := by
  intro h
  have inj := (identifies_iff three ref (by decide : (1 : Fin 3) ≠ 0)
    (fun _ : Fin 2 => groups 0)).mp h
  apply (by decide : (0 : Fin 4) ≠ 2)
  apply inj; funext j; simp [groups]

-- No comparisons at all are necessary for a single voter.
example : ∃ (S : Fin 0 → Set (Fin 1)) (decode : (Fin 0 → Bool) → Fin 1),
    ∀ F : SocialWelfareFunction (Fin 3) (Fin 1), IsPareto F → IsIIA F →
      IsDictator F (decode (fun j => observation F ref 1 0 (S j))) :=
  (observation_bound three ref (by decide : (1 : Fin 3) ≠ 0) 0).mpr (by decide)

end MathlibExtTest.GameTheory.SocialChoice.DecisiveProfiles
