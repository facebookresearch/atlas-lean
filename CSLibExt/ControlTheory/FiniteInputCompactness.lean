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
# Finite-input safety compactness

With a finite input alphabet, safe finite runs of every length from a given start imply
one infinite safe run. A state with arbitrarily long safe continuations has a successor
with that same property: otherwise the finitely many successor obstructions have a common
finite bound. The safety predicate may vary with time, and the state space may be infinite.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- A safe run of `horizon` transitions, including both the initial and the final state.
The time argument is the absolute time of the initial state. -/
def CanStayThrough (S : Cslib.FLTS X U) (safe : ℕ → X → Prop) : ℕ → ℕ → X → Prop
  | 0, t, x => safe t x
  | k + 1, t, x => safe t x ∧ ∃ u, CanStayThrough S safe k (t + 1) (S.tr x u)

private theorem canStayThrough_dropLast (S : Cslib.FLTS X U) (safe : ℕ → X → Prop)
    {k t : ℕ} {x : X} (run : CanStayThrough S safe (k + 1) t x) :
    CanStayThrough S safe k t x := by
  induction k generalizing t x with
  | zero => exact run.1
  | succ k ih =>
    obtain ⟨initial, u, tail⟩ := run
    exact ⟨initial, u, ih tail⟩

/-- A safe finite run can be truncated at any earlier horizon. -/
theorem canStayThrough_of_le (S : Cslib.FLTS X U) (safe : ℕ → X → Prop)
    {small large t : ℕ} {x : X} (hle : small ≤ large)
    (run : CanStayThrough S safe large t x) : CanStayThrough S safe small t x := by
  induction hle with
  | refl => exact run
  | step _ ih => exact ih (canStayThrough_dropLast S safe run)

private theorem safeSuccessor [Finite U] (S : Cslib.FLTS X U) (safe : ℕ → X → Prop)
    (t : ℕ) (x : X) (good : ∀ k, CanStayThrough S safe k t x) :
    ∃ u, ∀ k, CanStayThrough S safe k (t + 1) (S.tr x u) := by
  classical
  let : Fintype U := Fintype.ofFinite U
  by_contra! blocked
  choose obstruction hobstruction using blocked
  let bound := Finset.univ.sup obstruction
  obtain ⟨_, u, survives⟩ := good (bound + 1)
  have within : obstruction u ≤ bound := Finset.le_sup (f := obstruction) (Finset.mem_univ u)
  exact hobstruction u (canStayThrough_of_le S safe within survives)

/-- For finite inputs, an infinite safe trajectory exists precisely when safe finite
runs exist at every horizon. The same total input stream witnesses all times. -/
theorem exists_safe_trajectory_iff [Finite U] (S : Cslib.FLTS X U)
    (safe : ℕ → X → Prop) (x₀ : X) :
    (∃ input : ℕ → U, ∀ n, safe n (trajectory S x₀ input n)) ↔
      ∀ k, CanStayThrough S safe k 0 x₀ := by
  constructor
  · rintro ⟨input, safeRun⟩ k
    have fromTime (t : ℕ) : CanStayThrough S safe k t (trajectory S x₀ input t) := by
      induction k generalizing t with
      | zero => exact safeRun t
      | succ k ih =>
        have tail := ih (t + 1)
        rw [trajectory_succ] at tail
        exact ⟨safeRun t, input t, tail⟩
    simpa only [trajectory_zero] using fromTime 0
  · intro good
    let State := {p : ℕ × X // ∀ k, CanStayThrough S safe k p.1 p.2}
    let chooseInput (p : State) : U :=
      Classical.choose (safeSuccessor S safe p.val.1 p.val.2 p.property)
    let advance (p : State) : State := ⟨(p.val.1 + 1, S.tr p.val.2 (chooseInput p)),
      Classical.choose_spec (safeSuccessor S safe p.val.1 p.val.2 p.property)⟩
    let run (n : ℕ) : State := Nat.rec ⟨(0, x₀), good⟩ (fun _ p => advance p) n
    let input (n : ℕ) : U := chooseInput (run n)
    have clock (n : ℕ) : (run n).val.1 = n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change (run n).val.1 + 1 = n + 1
        rw [ih]
    have trajectoryEq : (fun n => (run n).val.2) = trajectory S x₀ input :=
      eq_trajectory_of_recurrence S x₀ input rfl (fun _ => rfl)
    refine ⟨input, fun n => ?_⟩
    have here : safe (run n).val.1 (run n).val.2 := (run n).property 0
    have state : (run n).val.2 = trajectory S x₀ input n := congrFun trajectoryEq n
    rwa [clock n, state] at here

end ControlTheory
