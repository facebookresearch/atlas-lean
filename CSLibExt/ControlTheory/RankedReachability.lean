/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Data.Nat.Find

/-!
# Rank-certified feedback reachability

A natural-valued rank that strictly decreases before a goal is reached bounds the first hit.
If each non-goal state in a region admits a decreasing transition that stays in the region,
a single state-only action map realizes this bound for every start there. No condition is
imposed on the state trajectory after its first hit.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- A natural-valued rank that decreases at every non-goal step bounds the first hit
by the starting rank, while the region holds through and including that hit. -/
theorem exists_first_hit_le_rank (run : ℕ → X) (region goal : X → Prop) (rank : X → ℕ)
    (start : region (run 0))
    (progress : ∀ n, region (run n) → ¬ goal (run n) →
      region (run (n + 1)) ∧ rank (run (n + 1)) < rank (run n)) :
    ∃ n, n ≤ rank (run 0) ∧ goal (run n) ∧ (∀ j ≤ n, region (run j)) ∧
      (∀ j < n, ¬ goal (run j)) := by
  classical
  have before (n : ℕ) (absent : ∀ j < n, ¬ goal (run j)) :
      region (run n) ∧ rank (run n) + n ≤ rank (run 0) := by
    induction n with
    | zero => exact ⟨start, le_rfl⟩
    | succ n ih =>
      obtain ⟨inRegion, bound⟩ := ih (fun j hj => absent j (Nat.lt_succ_of_lt hj))
      obtain ⟨nextRegion, drops⟩ := progress n inRegion (absent n (Nat.lt_succ_self n))
      exact ⟨nextRegion, by omega⟩
  have bounded : ∃ n ≤ rank (run 0), goal (run n) := by
    by_contra! absent
    have impossible := (before (rank (run 0) + 1)
      (fun j hj => absent j (Nat.le_of_lt_succ hj))).2
    omega
  obtain ⟨k, hk, hit⟩ := bounded
  have existsHit : ∃ n, goal (run n) := ⟨k, hit⟩
  let first := Nat.find existsHit
  have noEarlier (j : ℕ) (hj : j < first) : ¬ goal (run j) := Nat.find_min existsHit hj
  refine ⟨first, (Nat.find_min' existsHit hit).trans hk, Nat.find_spec existsHit, ?_, noEarlier⟩
  intro j hj
  exact (before j fun i hi => noEarlier i (lt_of_lt_of_le hi hj)).1

/-- Choose one state-only action map for every initial state in a region. It reaches the goal
within the start's rank, and the run remains inside the region up to the first hit. The
fallback supplies a total action at states where no progress obligation is imposed. -/
theorem exists_feedback_first_hit_le_rank (S : Cslib.FLTS X U) (fallback : U)
    (region goal : X → Prop) (rank : X → ℕ)
    (progress : ∀ x, region x → ¬ goal x → ∃ u, region (S.tr x u) ∧ rank (S.tr x u) < rank x) :
    ∃ action : X → U, ∀ x, region x →
      let run := trajectory (autonomous (fun y => S.tr y (action y))) x (fun _ => ())
      ∃ n, n ≤ rank x ∧ goal (run n) ∧ (∀ j ≤ n, region (run j)) ∧
        (∀ j < n, ¬ goal (run j)) := by
  classical
  let action (x : X) : U :=
    if h : region x ∧ ¬ goal x then Classical.choose (progress x h.1 h.2) else fallback
  have actionProgress (x : X) (inside : region x) (notGoal : ¬ goal x) :
      region (S.tr x (action x)) ∧ rank (S.tr x (action x)) < rank x := by
    simpa [action, inside, notGoal] using Classical.choose_spec (progress x inside notGoal)
  refine ⟨action, fun x inside => ?_⟩
  let A := autonomous (fun y => S.tr y (action y))
  let run := trajectory A x (fun _ => ())
  have init : run 0 = x := trajectory_zero A x _
  have descends (n : ℕ) (hn : region (run n)) (notGoal : ¬ goal (run n)) :
      region (run (n + 1)) ∧ rank (run (n + 1)) < rank (run n) := by
    change region (trajectory A x (fun _ => ()) (n + 1)) ∧
      rank (trajectory A x (fun _ => ()) (n + 1)) < rank (run n)
    rw [trajectory_succ]
    change region ((autonomous fun y => S.tr y (action y)).tr (run n) ()) ∧
      rank ((autonomous fun y => S.tr y (action y)).tr (run n) ()) < rank (run n)
    rw [autonomous_tr]
    exact actionProgress (run n) hn notGoal
  have hit := exists_first_hit_le_rank run region goal rank (init.symm ▸ inside) descends
  rw [init] at hit
  exact hit

end ControlTheory
