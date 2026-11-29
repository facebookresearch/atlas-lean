/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Executions of a hybrid automaton

The state must satisfy the domain on the half-open part of each interval, not at its right
endpoint. The guard and reset are checked at the actual junction, even when intervals have
length zero. Reachability uses only executions with finitely many intervals and a closed last
interval.

## References

* John Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004,
  Definitions 3.1–3.5, pp. 21–26, and Definition 4.1, p. 29.
  <https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf>
-/

public section

namespace ControlTheory.Hybrid

variable {Q : Type*} {n : ℕ} {N : WithTop ℕ}

local notation:max "Slot" N:max => {i : ℕ // (i : WithTop ℕ) ≤ N}
local notation "firstSlot" => (Subtype.mk 0 zero_le : Slot _)

private def Satisfies (H : Automaton Q n) (tr : Trajectory Q n N) : Prop :=
  let I := tr.time.interval
  (∀ i, (I i).start ∈ (I i).times) ∧
    (tr.mode firstSlot (I firstSlot).start, tr.state firstSlot (I firstSlot).start) ∈ H.init ∧
    (∀ (i : Slot N) (hi : ((i.val + 1 : ℕ) : WithTop ℕ) ≤ N),
      let j : Slot N := ⟨i.val + 1, hi⟩
      let t := (I j).start
      ∃ he : (tr.mode i t, tr.mode j t) ∈ H.edges,
        tr.state i t ∈ H.guard ⟨_, he⟩ ∧ tr.state j t ∈ H.reset ⟨_, he⟩ (tr.state i t)) ∧
    ∀ i, (∀ t ∈ (I i).times, tr.mode i t = tr.mode i (I i).start ∧
        HasDerivWithinAt (tr.state i) (H.field (tr.mode i t) (tr.state i t)) (I i).times t) ∧
      ∀ t : ℝ, (I i).start ≤ t → (t : WithTop ℝ) < (I i).stop →
        tr.state i t ∈ H.domain (tr.mode i t)

private def EndsAt (tr : Trajectory Q n N) (s : Q × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (k : ℕ) (hk : (k : WithTop ℕ) = N) (t : ℝ),
    let i : Slot N := ⟨k, hk.le⟩
    (tr.time.interval i).rightClosed ∧ (t : WithTop ℝ) = (tr.time.interval i).stop ∧
      (tr.mode i t, tr.state i t) = s

/-- **Executions of a hybrid automaton.** For a hybrid automaton with mode type `Q` and
locally Lipschitz mode fields on `EuclideanSpace ℝ (Fin n)`, a trajectory is an execution if:

* Every interval has its left endpoint, and the state at the first left endpoint is initial.
* At each junction the ordered pair of modes is an edge, the pre-jump state is in its guard,
  and the post-jump state is in its reset set at the pre-jump state.
* On each interval the mode is constant and the continuous curve has the prescribed derivative
  within that interval. The domain test is only from the left endpoint up to, but not including,
  the right endpoint (every time on a ray). It is vacuous on a singleton interval.

At a junction both segments are evaluated at the common endpoint, in their respective slots.
There is no time-divergence requirement for trajectories with infinitely many intervals. An
execution is finite exactly when there is a last slot and its interval includes its right
endpoint. Its final state is the pair of mode and continuous state there. The reachable set
consists of all such final states.

See John Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004, Definitions 3.1–3.5
(pp. 21–26) and 4.1 (p. 29). -/
def Automaton.executionSemantics (H : Automaton Q n) : ExecutionSemantics Q n where
  IsExecution := Satisfies H
  IsFiniteExecution := fun tr => Satisfies H tr ∧ ∃ (k : ℕ) (hk : (k : WithTop ℕ) = _),
    (tr.time.interval ⟨k, hk.le⟩).rightClosed
  HasFinalState := fun tr s => Satisfies H tr ∧ EndsAt tr s
  reachable := {s | ∃ (N : WithTop ℕ) (tr : Trajectory Q n N), Satisfies H tr ∧ EndsAt tr s}

/-- **Execution criterion.** Every start must belong to its interval and the first state
must be initial. Consecutive intervals must satisfy the edge, guard, and reset conditions at
their shared endpoint. Each interval must have constant mode and the prescribed derivative
within the interval, with domain membership tested strictly before its right endpoint. -/
theorem Automaton.isExecution_iff (H : Automaton Q n) (tr : Trajectory Q n N) :
    H.executionSemantics.IsExecution tr ↔
      let I := tr.time.interval
      (∀ i, (I i).start ∈ (I i).times) ∧
        (tr.mode firstSlot (I firstSlot).start, tr.state firstSlot (I firstSlot).start) ∈ H.init ∧
        (∀ (i : Slot N) (hi : ((i.val + 1 : ℕ) : WithTop ℕ) ≤ N),
          let j : Slot N := ⟨i.val + 1, hi⟩
          let t := (I j).start
          ∃ he : (tr.mode i t, tr.mode j t) ∈ H.edges,
            tr.state i t ∈ H.guard ⟨_, he⟩ ∧ tr.state j t ∈ H.reset ⟨_, he⟩ (tr.state i t)) ∧
        ∀ i, (∀ t ∈ (I i).times, tr.mode i t = tr.mode i (I i).start ∧
            HasDerivWithinAt (tr.state i) (H.field (tr.mode i t) (tr.state i t)) (I i).times t) ∧
          ∀ t : ℝ, (I i).start ≤ t → (t : WithTop ℝ) < (I i).stop →
            tr.state i t ∈ H.domain (tr.mode i t) :=
  Iff.rfl

/-- **Finite execution criterion.** A trajectory is a finite execution exactly when it is
an execution with a finite last index and an included right endpoint at that index. -/
theorem Automaton.isFiniteExecution_iff (H : Automaton Q n) (tr : Trajectory Q n N) :
    H.executionSemantics.IsFiniteExecution tr ↔ H.executionSemantics.IsExecution tr ∧
      ∃ (k : ℕ) (hk : (k : WithTop ℕ) = N), (tr.time.interval ⟨k, hk.le⟩).rightClosed :=
  Iff.rfl

/-- **Final-state criterion.** An execution has final state `s` exactly when its last index
is a natural number, the last interval includes its real right endpoint `t`, and its state
there is `s`. No other trajectory has a final state. -/
theorem Automaton.hasFinalState_iff (H : Automaton Q n) (tr : Trajectory Q n N)
    (s : Q × EuclideanSpace ℝ (Fin n)) :
    H.executionSemantics.HasFinalState tr s ↔ H.executionSemantics.IsExecution tr ∧
      ∃ (k : ℕ) (hk : (k : WithTop ℕ) = N) (t : ℝ),
        let i : Slot N := ⟨k, hk.le⟩
        (tr.time.interval i).rightClosed ∧ (t : WithTop ℝ) = (tr.time.interval i).stop ∧
          (tr.mode i t, tr.state i t) = s :=
  Iff.rfl

/-- **Reachability criterion.** A state is reachable exactly when some trajectory has that
state as its final state, in the execution semantics of `H`. -/
theorem Automaton.mem_reachable_iff (H : Automaton Q n) (s : Q × EuclideanSpace ℝ (Fin n)) :
    s ∈ H.executionSemantics.reachable ↔
      ∃ (N : WithTop ℕ) (tr : Trajectory Q n N), H.executionSemantics.HasFinalState tr s :=
  Iff.rfl

end ControlTheory.Hybrid
