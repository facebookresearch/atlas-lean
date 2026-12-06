/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.KMerger
meta import CSLibExt.Algorithms.Lean.Greedy.KMerger

/-! # Tests of recursive merger shapes, threshold refills and successive invocations -/

namespace Cslib.Algorithms.Lean.KMerger.Tests

example : [arity 0, arity 1, arity 2, arity 3] = [2, 4, 16, 256] := by decide
example : [batch 0, batch 1, batch 2] = [8, 64, 4096] := by decide
example : words 1 = 32 ∧ words 2 = 672 := by decide
example : ringBase 0 7 ⟨1, by decide⟩ = 23 ∧ rightBase 0 7 = 39 := by decide

private def testRun : Runner ℕ ℕ 1 := fun count xs =>
  ((xs 0).take 2, count + 1, fun _ => (xs 0).drop 2)

/-- At exactly the threshold the child is not called; below it, one whole batch is appended. -/
example : (supply 2 testRun 0 ⟨3, [2, 4]⟩ (fun _ => [5, 6, 7])).2.1 = 0 := by decide
example : (supply 2 testRun 0 ⟨3, [2]⟩ (fun _ => [3, 4, 5])).1 = ⟨3, [2, 3, 4]⟩ := by decide
example : (supply 2 testRun 0 ⟨3, [2]⟩ (fun _ => [3, 4, 5])).2.2 0 = [5] := by decide

private def buf : Buffer ℕ := ⟨3, [2, 3, 4]⟩
example : buf.address 2 8 0 = 11 ∧ buf.address 2 8 1 = 8 := by decide
example : buf.afterRead 2 [3, 4] = ⟨0, [3, 4]⟩ := by decide

-- With four-word lines, the wrapped addresses 11 and 8 of `buf` both lie in line 2.
private def fourWordLines : IdealCache.Config := ⟨8, 4, by decide, by decide⟩
example : buf.line fourWordLines 2 8 0 = 2 ∧ buf.line fourWordLines 2 8 1 = 2 := by decide
example : leftBase 1 7 ⟨2, by decide⟩ = 71 := by decide
example : binary 3 [1, 5] [1, 4] = ([1, 1, 4], [5], []) := by decide
example : binary 2 [1, 1] [1] = ([1, 1], [], [1]) := by decide

/-- Two invocations on interleaved inputs agree with the next two slices of the merged sequence. -/
private meta def checkCalls (h total : ℕ) : Bool :=
  let k := arity h
  let n := batch h
  let input : Streams ℕ k := fun i => (List.range total).map (k * · + i.val)
  let (xs, st, tail) := invoke h (empty ℕ h) input
  let (ys, _, _) := invoke h st tail
  xs == (List.range (k * total)).take n && ys == ((List.range (k * total)).drop n).take n

#guard checkCalls 0 10
#guard checkCalls 1 19
#guard checkCalls 2 3
#guard checkCalls 2 512

/-- Drain a family of sorted streams, comparing *each* emitted batch with the next slice
of the reference merge. The extra empty call checks that no records are replayed. -/
private meta def checkUntilEmpty (h : ℕ) (input : Streams ℕ (arity h)) : Bool :=
  let expected := (List.ofFn input).flatten.mergeSort
  let rec go : ℕ → State ℕ h → Streams ℕ (arity h) → List ℕ → Bool
    | 0, _, _, rest => rest.isEmpty
    | fuel + 1, state, streams, rest =>
      let (xs, next, tail) := invoke h state streams
      xs == rest.take (batch h) && go fuel next tail (rest.drop (batch h))
  go (expected.length / batch h + 2) (empty ℕ h) input expected

-- Concatenated, not interleaved, blocks: the lowest stream can exhaust its group first.
#guard checkUntilEmpty 1 (fun i => (List.range 18).map (i.val * 18 + ·))
#guard checkUntilEmpty 2 (fun i => (List.range 18).map (i.val * 18 + ·))

-- Empty streams, heavy duplicates, and a tail much longer than its neighbors.
#guard checkUntilEmpty 1 (fun i => (List.range ([0, 140, 0, 29][i.val]!)).map (· / 3))
#guard checkUntilEmpty 2 (fun i => (List.range (if i.val % 4 = 0 then 0 else i.val ^ 2)).map
  (fun x => (x / 3) * 5 + i.val % 5))

end Cslib.Algorithms.Lean.KMerger.Tests
