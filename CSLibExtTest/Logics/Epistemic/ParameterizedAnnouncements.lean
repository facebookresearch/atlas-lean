/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.ParameterizedAnnouncements

open Cslib.Epistemic.Parameterized

namespace ParameterizedAnnouncementsTest

/-- `∃ i, p_i`: some agent has the proposition. -/
private def someP : Formula Unit := .ex 0 (.atom () 0)

/-- `⊥`, as `¬⊤`. -/
private def bot : Formula Unit := .not .top

example : (complete Unit).IsRegular := isRegular_complete Unit

example : (complete Bool).IsRegular := isRegular_complete Bool

example : someP.IsClosed := rfl

example : ¬ (Formula.atom () 0 : Formula Unit).IsClosed := by
  simp [Formula.IsClosed, Formula.freeVars]

example : (Formula.ex 1 (.poss 1 (.eqAdd 1 1 0)) : Formula Unit).IsClosed := rfl

example : someP.IsPPAL := trivial

example : ¬ (Formula.star someP bot).IsPPAL := id

example : ¬ (Formula.iter 2 someP bot).IsPPAL := id

/-- The state with one agent and no proposition does not satisfy `∃ i, p_i`. -/
example : [∅] ∉ (complete Unit).satSet someP := by
  simp [ParamKripke.satSet, ParamKripke.SatIn, someP, complete]

/-- Its agent considers possible the state where it has the proposition. -/
example : [∅] ∈ (complete Unit).satSet (.ex 0 (.poss 0 someP)) := by
  refine ⟨0, Nat.zero_lt_one, [{()}], trivial, ⟨Nat.zero_lt_one, rfl⟩, 0, Nat.zero_lt_one, ?_⟩
  exact ⟨{()}, rfl, Finset.mem_singleton_self _⟩

/-- After the announcement that no agent has the proposition, no agent considers such a state
possible. -/
example : [∅] ∈ (complete Unit).satSet (.announce (.not someP) (.not (.ex 0 (.poss 0 someP)))) := by
  rintro - ⟨n, -, t, ⟨-, ht⟩, -, ht'⟩
  exact ht ht'

/-- The announcement iterated twice of a formula true everywhere changes nothing. -/
example (s : List (Finset Unit)) :
    s ∈ (complete Unit).satSet (.iter 2 .top .top) := fun _ _ => trivial

/-- `{∃ i, p_i !}^* ⊥` holds where `∃ i, p_i` fails: one announcement removes the state. -/
example : [∅] ∈ (complete Unit).satSet (.star someP bot) := by
  refine ⟨1, fun h => absurd h ?_⟩
  rintro ⟨n, hn, a, ha, hmem⟩
  change n < 1 at hn
  obtain rfl : n = 0 := by omega
  simp only [Function.update_self] at ha
  change some ∅ = some a at ha
  cases ha
  simp at hmem

/-- `{∃ i, p_i !}^* ⊥` fails where `∃ i, p_i` holds: the state is never removed. -/
example : [{()}] ∉ (complete Unit).satSet (.star someP bot) := by
  have hφ : ∀ (Q : List (Finset Unit) → Prop),
      (complete Unit).SatIn Q someP [{()}] (fun _ => 0) :=
    fun _ => ⟨0, Nat.zero_lt_one, {()}, rfl, Finset.mem_singleton_self _⟩
  have key : ∀ (k : ℕ) (P : List (Finset Unit) → Prop), P [{()}] →
      ¬ iterAnnounce (fun Q t => (complete Unit).SatIn Q someP t (fun _ => 0))
        (fun Q => (complete Unit).SatIn Q bot [{()}] (fun _ => 0)) [{()}] k P := by
    intro k
    induction k with
    | zero => intro P _ h; exact h trivial
    | succ k ih => intro P hP h; exact ih _ ⟨hP, hφ P⟩ (h (hφ P))
  rintro ⟨k, hk⟩
  exact key k _ trivial hk

end ParameterizedAnnouncementsTest
