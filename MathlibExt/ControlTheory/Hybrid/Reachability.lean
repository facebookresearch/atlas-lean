/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.HalfOpenExecution

/-!
# Finite hybrid executions and reachability

A finite execution has finitely many intervals and an included right endpoint in the last
interval. A state is reachable if it is the final state of a finite execution.

## References

* John Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004,
  Definition 3.5, p. 26, and Definition 4.1, p. 29.
  <https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf>
-/

public section

namespace ControlTheory.Hybrid

variable {Q : Type*} {n : ℕ} {N : WithTop ℕ}

/-- **Trajectory endpoint.** `tr.EndsAt s` means `tr` has a natural-number last index, the
last interval includes its real right endpoint, and the mode and continuous state there
form `s`. This condition does not assert that `tr` is an execution. -/
inductive Trajectory.EndsAt (tr : Trajectory Q n N) (s : Q × EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The pair at the included right endpoint of the last segment is the trajectory's endpoint. -/
  | atLast (k : ℕ) (hk : (k : WithTop ℕ) = N) (t : ℝ)
      (closed : (tr.time.interval ⟨k, hk.le⟩).rightClosed)
      (atStop : (t : WithTop ℝ) = (tr.time.interval ⟨k, hk.le⟩).stop)
      (state_eq : (tr.mode ⟨k, hk.le⟩ t, tr.state ⟨k, hk.le⟩ t) = s) : EndsAt tr s

/-- **Final state of a hybrid execution.** A trajectory has final state `s` for `H` if it
is an execution of `H` and ends at `s`. An open or unbounded last interval, or infinitely
many intervals, gives no final state. -/
structure Automaton.HasFinalState (H : Automaton Q n) (tr : Trajectory Q n N)
    (s : Q × EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The trajectory is an execution of the automaton. -/
  execution : H.IsExecution tr
  /-- The trajectory ends at the specified state. -/
  endsAt : tr.EndsAt s

/-- **Finite hybrid execution.** An execution is finite if it has a final state: there is a
last interval and it includes its right endpoint. Having finitely many intervals alone does
not suffice. -/
structure Automaton.IsFiniteExecution (H : Automaton Q n) (tr : Trajectory Q n N) : Prop where
  /-- The execution's final state exists. -/
  has_finalState : ∃ s, H.HasFinalState tr s

/-- **Finiteness from a final state.** An execution with a specified final state is finite. -/
theorem Automaton.HasFinalState.isFiniteExecution {H : Automaton Q n} {tr : Trajectory Q n N}
    {s : Q × EuclideanSpace ℝ (Fin n)} (h : H.HasFinalState tr s) : H.IsFiniteExecution tr :=
  ⟨⟨s, h⟩⟩

/-- **Reachable states.** The reachable set consists of the final states of executions with
finitely many intervals and an included right endpoint in the last interval. See John Lygeros,
*Lecture Notes on Hybrid Systems*, ENSIETA, 2004, Definition 4.1 (p. 29). -/
def Automaton.reachable (H : Automaton Q n) : Set (Q × EuclideanSpace ℝ (Fin n)) :=
  {s | ∃ (N : WithTop ℕ) (tr : Trajectory Q n N), H.HasFinalState tr s}

/-- **Reachability from a final state.** The final state of any execution of `H` is reachable. -/
theorem Automaton.HasFinalState.mem_reachable {H : Automaton Q n} {tr : Trajectory Q n N}
    {s : Q × EuclideanSpace ℝ (Fin n)} (h : H.HasFinalState tr s) : s ∈ H.reachable :=
  ⟨N, tr, h⟩

/-- **Execution witnessing reachability.** Each reachable state is the final state of some
execution. -/
theorem Automaton.exists_finalState_of_mem_reachable {H : Automaton Q n}
    {s : Q × EuclideanSpace ℝ (Fin n)} (h : s ∈ H.reachable) :
    ∃ (N : WithTop ℕ) (tr : Trajectory Q n N), H.HasFinalState tr s :=
  h

end ControlTheory.Hybrid
