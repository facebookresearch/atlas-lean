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
# Correctness and bounds of the Bentley–Ottmann sweep

The complete event invariant combines the order of the active segments, the adjacent-pair
queue rule and the absence of earlier unreported intersections. The reference interpreter's
soundness and local update bounds are proved in `BentleyOttmann`; the global theorem below is
deferred. The time clause is for the abstract charge, not a runtime claim about list operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

/-- **Bentley–Ottmann plane sweep.** For a family of `n` closed real line segments in general
position, the complete sweep of endpoints and adjacent-pair crossings emits each intersection
point exactly once in increasing abscissa order. The execution has `2 * n + m` events, where `m`
is the number of reported intersections. In the abstract arithmetic model, charge `2 * n`
endpoint insertions, six operations per event (one extraction and up to five status operations),
and two operations per adjacency edit (a queue operation and a crossing calculation or key
lookup). Charge each operation `1 + ⌈log₂ (n + 1)⌉`, for modeled work at most
`15 * (2 * n + m) * (1 + ⌈log₂ (n + 1)⌉)`. Every reached state uses at most `4 * n` status and
queue slots, excluding the reports consumed by the caller. The bound measures neither the
reference list interpreter's running time nor the space of a caller's output buffer.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 4, pp. 25–29,
<https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>. -/
theorem_wanted bentleyOttmann_planeSweep {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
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
          ∃ i j, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2) ∧
        abstractWork n events.length edits ≤
          15 * (2 * n + points.length) * (1 + Nat.clog 2 (n + 1))

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
