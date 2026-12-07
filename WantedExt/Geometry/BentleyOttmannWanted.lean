/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann

/-!
# Correctness and live slots of the Bentley–Ottmann reference sweep

The global correctness invariant combines the order of the active segments, the adjacent-pair
queue rule and the absence of earlier unreported intersections. The reference interpreter's
soundness and local edit bound are proved in `BentleyOttmann`; completeness, output order,
event count and the global live-slot bound are deferred below. No running-time result is stated.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

/-- **Reporting and live slots of the Bentley–Ottmann reference sweep.** For `n` closed real
line segments in general position (no vertical segment, no endpoint on another segment,
no triple intersection, and distinct endpoint or intersection points having distinct
abscissas), the sweep emits each intersection exactly once in increasing abscissa order.
The execution extracts `2 * n + m` events, where `m` is the number of reported intersections.
Every reachable state uses at most `4 * n` status and queue slots, excluding the reports
consumed by the caller. This is a property of the list-based reference sweep; no running-time
bound or space bound for a caller's output buffer is stated.

The sweep is due to Bentley and Ottmann (<https://doi.org/10.1109/TC.1979.1675432>); the
linear-space modification is due to Brown (<https://doi.org/10.1109/TC.1981.6312179>).
The event rules follow Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 4,
pp. 25–29, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>. -/
theorem_wanted bentleyOttmann_referenceSweep {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (h : GeneralPosition S) :
    (∀ s : State ℝ n, Reachable S s → s.status.length + s.queue.length ≤ 4 * n) ∧
    ∃ (events : List (Event ℝ n)) (edits : ℕ) (points : List (ℝ × ℝ)),
      Execution S initial events edits ∧
        reports S = some points ∧
        (events.filterMap fun
          | .crossing _ z => some z
          | _ => none) = points ∧
        events.length = 2 * n + points.length ∧
        points.Pairwise (fun p q => p.1 < q.1) ∧
        (∀ p, p ∈ points ↔
          ∃ i j, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2)

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
