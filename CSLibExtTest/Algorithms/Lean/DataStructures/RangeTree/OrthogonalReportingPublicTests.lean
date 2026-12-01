/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DataStructures.RangeTree.OrthogonalReporting
public import Mathlib.Data.Int.Order.Basic

/-! # Client-side range reporting tests

Use only the public import: checking the correctness and work statements does not require
access to the internal search, box predicate, or height-budget implementations.
-/

namespace Cslib.Algorithms.Lean.RangeTree.OrthogonalReporting

private theorem singleInterval (p : ℤ) :
    inBox (fun _ (x : ℤ) => x) [(0, 2)] p = true ↔ 0 ≤ p ∧ p ≤ 2 := by
  rw [inBox_eq_true_iff]
  constructor
  · intro h
    have hh := h 0 (Nat.zero_lt_succ 0)
    change 0 ≤ p ∧ p ≤ 2 at hh
    exact hh
  · intro h i hi
    change i < 1 at hi
    have he : i = 0 := by omega
    subst i
    exact h

example (xs : List ℤ) (p : ℤ) :
    let r := (OrdinaryIndex.build (fun _ (x : ℤ) => x) 0 xs).report [] (0, 2) rfl
    p ∈ r.points ↔ p ∈ xs ∧ 0 ≤ p ∧ p ≤ 2 := by
  dsimp only
  have h := (ordinaryRangeReporting (fun _ (x : ℤ) => x) xs [] (0, 2)).1
  have boxes : p ∈ ((OrdinaryIndex.build (fun _ (x : ℤ) => x) 0 xs).report [] (0, 2) rfl).points ↔
      p ∈ xs.filter (inBox (fun _ (x : ℤ) => x) [(0, 2)]) := h.mem_iff
  rw [boxes, List.mem_filter]
  exact and_congr_right fun _ => singleInterval p

example (xs : List ℤ) (q : ℤ × ℤ) :
    let r := (OrdinaryIndex.build (fun _ (x : ℤ) => x) 0 xs).report [] q rfl
    r.search + r.points.length ≤ 10 * (Nat.clog 2 xs.length + 1) + r.points.length := by
  simpa only [Result.work_eq_search_add_length, reportingScale_eq] using
    (oneDimensionalRangeReporting (fun x : ℤ => x) xs q).2.2

-- Querying a prepared index needs no `LinearOrder` in the client's scope.
example {α β : Type} (idx : OrdinaryIndex α β 0) (x : α) : Result β :=
  idx.report [] (x, x) rfl

example {α β : Type} (idx : LayeredIndex α β 1) (x : α) : Result β :=
  idx.report [(x, x)] (x, x) (x, x) rfl

end Cslib.Algorithms.Lean.RangeTree.OrthogonalReporting
