/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.ReachClosure

/-!
# Tests for reachability by repeated relaxation

On the path `0 → 1 → 2 → 3`, where each index `e > 0` has the single predecessor `e - 1`, the
closure from `0` flags every index and the closure from `2` flags `2` and `3` only. An index whose
predecessor lies outside the `N` flags is not reached.
-/

namespace MathlibExtTest.ReachClosure

open MetaMathlibExt.ReachClosure Relation

/-- The predecessors of the path `0 → 1 → 2 → 3 → ⋯`. -/
def pathPreds (e : ℕ) : List ℕ := if e = 0 then [] else [e - 1]

example : closure 4 pathPreds 0 = [true, true, true, true] := by decide

example : closure 4 pathPreds 2 = [false, false, true, true] := by decide

/-- A predecessor at or beyond `N` does not count: `1 → 0` with `N = 1` reaches only `0`. -/
example : closure 1 (fun e => if e = 0 then [1] else []) 0 = [true] := by decide

/-- `closure_iff` turns the computed flags into a reachability proof. -/
example : ReflTransGen (fun d e => d < 4 ∧ d ∈ pathPreds e) 0 3 :=
  (closure_iff (N := 4) (preds := pathPreds) (s := 0) (e := 3) (by decide) (by decide)).1
    (by decide)

/-- And a missing flag into non-reachability. -/
example : ¬ ReflTransGen (fun d e => d < 4 ∧ d ∈ pathPreds e) 2 1 := fun h =>
  absurd ((closure_iff (N := 4) (preds := pathPreds) (s := 2) (e := 1) (by decide)
    (by decide)).2 h) (by decide)

end MathlibExtTest.ReachClosure
