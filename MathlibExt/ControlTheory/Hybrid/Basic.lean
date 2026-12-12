/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

/-!
# Data for hybrid executions

A hybrid time set indexes contiguous real intervals by the natural numbers up to a last index
or by all natural numbers. A trajectory has a mode curve and a continuous-state curve for each
interval. Its curves are represented by functions on `ℝ` and used only on their own interval.

## References

* John Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004,
  Definitions 3.1–3.3, pp. 21, 23, 25.
  <https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf>
-/

public section

namespace ControlTheory.Hybrid

/-- **Time interval.** The left endpoint is a real number no larger than the right endpoint.
The left endpoint is included unless the interval is empty. The right endpoint can be included
only if finite; an infinite right endpoint gives a ray. -/
structure TimeInterval where
  /-- The left endpoint. -/
  start : ℝ
  /-- The right endpoint, possibly `⊤`. -/
  stop : WithTop ℝ
  /-- Whether the right endpoint is included. -/
  rightClosed : Prop
  /-- The endpoints are ordered. -/
  start_le_stop : (start : WithTop ℝ) ≤ stop
  /-- An included right endpoint is finite. -/
  stop_ne_top : rightClosed → stop ≠ ⊤

/-- **Times of an interval.** The real times between the endpoints, including the right
endpoint only when `I.rightClosed`. -/
def TimeInterval.times (I : TimeInterval) : Set ℝ :=
  {t | I.start ≤ t ∧ ((t : WithTop ℝ) < I.stop ∨ I.rightClosed ∧ (t : WithTop ℝ) = I.stop)}

/-- **Membership in an interval.** A real time must be at or after the start and either before
its stop, or at its stop if the latter is included. -/
theorem TimeInterval.mem_times_iff (I : TimeInterval) (t : ℝ) :
    t ∈ I.times ↔
      I.start ≤ t ∧ ((t : WithTop ℝ) < I.stop ∨ I.rightClosed ∧ (t : WithTop ℝ) = I.stop) :=
  Iff.rfl

/-- **Closed interval of times.** An included finite stop `b` gives the closed interval
from `I.start` to `b`, including when both endpoints coincide. -/
theorem TimeInterval.times_eq_Icc (I : TimeInterval) {b : ℝ} (hc : I.rightClosed)
    (hb : I.stop = ↑b) : I.times = Set.Icc I.start b := by
  ext t
  simp [mem_times_iff, hc, hb, le_iff_lt_or_eq]

/-- **Half-open interval of times.** An excluded finite stop `b` gives the left-closed,
right-open interval from `I.start` to `b`. -/
theorem TimeInterval.times_eq_Ico (I : TimeInterval) {b : ℝ} (hc : ¬ I.rightClosed)
    (hb : I.stop = ↑b) : I.times = Set.Ico I.start b := by
  ext t
  simp [mem_times_iff, hc, hb]

/-- **Ray of times.** An infinite stop gives all real times from `I.start` onward. -/
theorem TimeInterval.times_eq_Ici (I : TimeInterval) (hb : I.stop = ⊤) :
    I.times = Set.Ici I.start := by
  ext t
  simp [mem_times_iff, hb]

local notation:max "Slot" N:max => {i : ℕ // (i : WithTop ℕ) ≤ N}

/-- **Hybrid time set.** The intervals are indexed from `0` through `N` if `N` is finite,
and by all natural numbers if `N = ⊤`. Every interval with a successor is closed at the
right and ends at the start of its successor. Zero-length intervals are allowed and no
condition is imposed on the limit of the switching times. -/
structure TimeSet (N : WithTop ℕ) where
  /-- The interval of each segment. -/
  interval : Slot N → TimeInterval
  /-- At a junction, the first interval includes its right endpoint, which is the second
  interval's left endpoint. -/
  joins (i : Slot N) (hi : ((i.val + 1 : ℕ) : WithTop ℕ) ≤ N) :
    (interval i).rightClosed ∧ (interval i).stop = ↑(interval ⟨i.val + 1, hi⟩).start

/-- **Hybrid trajectory.** A hybrid time set with a mode curve and a continuous-state curve
for each segment. The curves are represented by functions on `ℝ`; the execution conditions
use their restrictions to their own intervals. -/
structure Trajectory (Q : Type*) (n : ℕ) (N : WithTop ℕ) where
  /-- The hybrid time set. -/
  time : TimeSet N
  /-- The mode as a function of time on each interval. -/
  mode : Slot N → ℝ → Q
  /-- The continuous state as a function of time on each interval. -/
  state : Slot N → ℝ → EuclideanSpace ℝ (Fin n)

/-- **Hybrid automaton.** The state space is `Q × EuclideanSpace ℝ (Fin n)`, with arbitrary
mode type `Q`. Each mode has a locally Lipschitz vector field and a domain. Each edge (an
ordered pair of modes in `edges`) has a guard and a set-valued reset. `init` specifies the
initial states. -/
structure Automaton (Q : Type*) (n : ℕ) where
  /-- The vector field for each mode. -/
  field : Q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- The fields are locally Lipschitz in the continuous state. -/
  locallyLipschitz (q : Q) : LocallyLipschitz (field q)
  /-- The set of initial states. -/
  init : Set (Q × EuclideanSpace ℝ (Fin n))
  /-- The domain of each mode. -/
  domain : Q → Set (EuclideanSpace ℝ (Fin n))
  /-- The allowed ordered pairs of modes. -/
  edges : Set (Q × Q)
  /-- The enabling set for each edge. -/
  guard : edges → Set (EuclideanSpace ℝ (Fin n))
  /-- The possible reset values for an edge and a pre-jump state. -/
  reset : edges → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))

end ControlTheory.Hybrid
