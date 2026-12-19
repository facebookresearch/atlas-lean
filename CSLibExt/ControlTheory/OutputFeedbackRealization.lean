/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Prescribed runs under output feedback

A time-independent action map sees only the current observation. To reproduce a prescribed
state run, each observation must have one input that is eligible at every visit producing
that observation, even if the underlying states are different. With a finite input type,
compatibility on every finite prefix is enough for a single map that works at all times.
-/

@[expose] public section

namespace ControlTheory

variable {X U Y : Type*}

/-- The input takes the prescribed step and is permitted at its time and source state. -/
def OutputStepEligible (S : Cslib.FLTS X U) (run : ℕ → X)
    (permit : ℕ → X → U → Prop) (n : ℕ) (u : U) : Prop :=
  S.tr (run n) u = run (n + 1) ∧ permit n (run n) u

/-- An observation-based action map realizes the prescribed run with permitted inputs
exactly when the initial state matches and every selected input is eligible. -/
theorem outputFeedback_realizes_iff (S : Cslib.FLTS X U) (observe : X → Y) (action : Y → U)
    (x : X) (run : ℕ → X) (permit : ℕ → X → U → Prop) :
    (run = trajectory (autonomous (fun y => S.tr y (action (observe y)))) x (fun _ => ()) ∧
      ∀ n, permit n (run n) (action (observe (run n)))) ↔
    run 0 = x ∧ ∀ n, OutputStepEligible S run permit n (action (observe (run n))) := by
  let A := autonomous (fun y => S.tr y (action (observe y)))
  have act (y : X) : A.tr y () = S.tr y (action (observe y)) := autonomous_tr _ y ()
  change (run = trajectory A x (fun _ => ()) ∧ _) ↔ _
  constructor
  · rintro ⟨same, allowed⟩
    refine ⟨(congrFun same 0).trans (trajectory_zero A x _), fun n => ⟨?_, allowed n⟩⟩
    have step := trajectory_succ A x (fun _ => ()) n
    rw [act, ← same] at step
    exact step.symm
  · rintro ⟨initial, every⟩
    refine ⟨eq_trajectory_of_recurrence A x _ initial ?_, fun n => (every n).2⟩
    intro n
    rw [act]
    exact (every n).1.symm

/-- A single time-independent observation-based map chooses a common eligible input for
all visits with a given observation. Unvisited observations impose no step constraint. -/
theorem exists_outputFeedback_iff (S : Cslib.FLTS X U) (observe : X → Y)
    (run : ℕ → X) (permit : ℕ → X → U → Prop) :
    (∃ action : Y → U, ∀ n, OutputStepEligible S run permit n (action (observe (run n)))) ↔
      ∀ y, ∃ u, ∀ n, observe (run n) = y → OutputStepEligible S run permit n u := by
  constructor
  · rintro ⟨action, eligible⟩ y
    refine ⟨action y, fun n seen => ?_⟩
    rw [← seen]
    exact eligible n
  · intro common
    choose action works using common
    exact ⟨action, fun n => works (observe (run n)) n rfl⟩

/-- For finite inputs, if every finite prefix admits an observation-based map, then one
such map works for the whole run. The prefix of length `k` checks steps strictly below `k`.
No finiteness assumption on the states or observations is needed. -/
theorem exists_outputFeedback_iff_forall_prefix [Finite U] (S : Cslib.FLTS X U)
    (observe : X → Y) (run : ℕ → X) (permit : ℕ → X → U → Prop) :
    (∃ action : Y → U, ∀ n, OutputStepEligible S run permit n (action (observe (run n)))) ↔
      ∀ k : ℕ, ∃ action : Y → U,
        ∀ n < k, OutputStepEligible S run permit n (action (observe (run n))) := by
  constructor
  · rintro ⟨action, works⟩ _
    exact ⟨action, fun n _ => works n⟩
  · intro prefixes
    apply (exists_outputFeedback_iff S observe run permit).mpr
    intro y
    classical
    let : Fintype U := Fintype.ofFinite U
    by_contra missing
    have fails (u : U) : ∃ n, observe (run n) = y ∧ ¬ OutputStepEligible S run permit n u := by
      by_contra none
      apply missing
      refine ⟨u, fun n seen => ?_⟩
      exact Classical.byContradiction fun bad => none ⟨n, seen, bad⟩
    choose witness obstructs using fails
    let k := Finset.univ.sup witness
    obtain ⟨action, works⟩ := prefixes (k + 1)
    let u := action y
    have bound : witness u ≤ k := Finset.le_sup (f := witness) (Finset.mem_univ u)
    have eligible := works (witness u) (Nat.lt_succ_of_le bound)
    rw [(obstructs u).1] at eligible
    exact (obstructs u).2 eligible

end ControlTheory
