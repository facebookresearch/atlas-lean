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

The domain is required on the half-open part of each interval. The guard and reset are checked
at the actual junction, even when intervals have length zero.

## References

* John Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004,
  Definition 3.4, p. 25. <https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf>
-/

public section

namespace ControlTheory.Hybrid

variable {Q : Type*} {n : ℕ} {N : WithTop ℕ}

local notation:max "Slot" N:max => {i : ℕ // (i : WithTop ℕ) ≤ N}
local notation "firstSlot" => (Subtype.mk 0 zero_le : Slot _)

/-- **Executions of a hybrid automaton.** For modes of type `Q` and locally Lipschitz vector
fields on `EuclideanSpace ℝ (Fin n)`, a trajectory is an execution if:

* Every interval contains its left endpoint, and the state at the first left endpoint is initial.
* At each junction the ordered pair of modes is an edge, the pre-jump state belongs to its guard,
  and the post-jump state belongs to its reset set at the pre-jump state.
* On each interval the mode is constant and the continuous curve has the prescribed derivative
  within the interval. Domain membership is required from the left endpoint up to, but not
  including, the right endpoint (at all times in a ray). It is vacuous on a singleton interval.

At a junction both segments are evaluated at their common time, using their respective slots.
There is no time-divergence requirement for trajectories with infinitely many intervals.

See John Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004, Definition 3.4 (p. 25). -/
structure Automaton.IsExecution (H : Automaton Q n) (tr : Trajectory Q n N) : Prop where
  /-- Every segment contains its left endpoint. -/
  start_mem (i : Slot N) : (tr.time.interval i).start ∈ (tr.time.interval i).times
  /-- The pair of mode and state at the first segment's start is initial. -/
  initial : (tr.mode firstSlot (tr.time.interval firstSlot).start,
    tr.state firstSlot (tr.time.interval firstSlot).start) ∈ H.init
  /-- Consecutive segments satisfy the edge, guard, and reset conditions at the common time. -/
  jump (i : Slot N) (hi : ((i.val + 1 : ℕ) : WithTop ℕ) ≤ N) :
    let j : Slot N := ⟨i.val + 1, hi⟩
    let t := (tr.time.interval j).start
    ∃ he : (tr.mode i t, tr.mode j t) ∈ H.edges,
      tr.state i t ∈ H.guard ⟨_, he⟩ ∧ tr.state j t ∈ H.reset ⟨_, he⟩ (tr.state i t)
  /-- The mode at any time of the segment equals its mode at the start. -/
  mode_eq (i : Slot N) (t : ℝ) (ht : t ∈ (tr.time.interval i).times) :
    tr.mode i t = tr.mode i (tr.time.interval i).start
  /-- The trajectory solves the mode's ODE within the actual interval. -/
  flow (i : Slot N) (t : ℝ) (ht : t ∈ (tr.time.interval i).times) :
    HasDerivWithinAt (tr.state i) (H.field (tr.mode i t) (tr.state i t))
      (tr.time.interval i).times t
  /-- Domain membership is required only on the half-open interval. -/
  domain_mem (i : Slot N) (t : ℝ) (hstart : (tr.time.interval i).start ≤ t)
      (hstop : (t : WithTop ℝ) < (tr.time.interval i).stop) :
    tr.state i t ∈ H.domain (tr.mode i t)

end ControlTheory.Hybrid
