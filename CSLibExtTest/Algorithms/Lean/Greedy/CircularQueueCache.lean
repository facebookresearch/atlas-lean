/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Greedy.CircularQueueCache
meta import CSLibExt.Algorithms.Lean.Greedy.CircularQueueCache
meta import CSLibExt.Algorithms.Lean.Greedy.IdealCache
meta import CSLibExt.Algorithms.Lean.Greedy.OfflineCaching

namespace Cslib.Algorithms.Lean.CircularQueueCacheTest

open CircularQueueCache

private def twoLines : IdealCache.Config := ⟨8, 4, by decide, by decide⟩
private def wrap : State 9 := ⟨8, 0⟩

-- Two cold misses on successive legal inserts, even though a line holds four words.
example : addresses 0 wrap [.enqueue, .enqueue] = some [8, 0] := by decide
example : twoLines.lineRequests [8, 0] = [2, 0] := by decide

-- The first dequeue of a full queue uses its head; an enqueue into the freed slot wraps back.
example : addresses 3 (⟨1, 2⟩ : State 2) [.dequeue, .enqueue] = some [4, 4] := by decide
example : addresses 0 (⟨0, 2⟩ : State 2) [.enqueue] = none := by decide
example : addresses 0 (⟨0, 0⟩ : State 2) [.dequeue] = none := by decide
example : addresses 0 wrap [.enqueue, .dequeue, .dequeue] = none := by decide
example : addresses 0 wrap [] = some [] := by decide

-- Reuse the actual optimal-replacement implementation for cold misses: no artificial
-- charge for switching between head and tail, even when the buffer is unaligned.
private meta def checkMisses (cache : IdealCache.Config) (start : State 9) : IO Unit := do
  let count (base : ℕ) (s : State 9) (ops : List Op) :=
    (addresses base s ops).map (IdealCache.Config.cacheMisses cache)
  unless count 0 start [.enqueue, .enqueue] == some 2 do
    throw (IO.userError "Expected consecutive cold misses when wrapping from 8 to 0")
  let xs := addresses 3 (⟨0, 0⟩ : State 5)
    [.enqueue, .enqueue, .enqueue, .enqueue, .enqueue, .dequeue, .dequeue, .dequeue,
     .dequeue, .dequeue, .enqueue, .enqueue]
  unless xs.map (IdealCache.Config.cacheMisses cache) == some 2 do
    throw (IO.userError "The five words at addresses 3 to 7 occupy only two lines")
  unless count 0 start [] == some 0 do
    throw (IO.userError "An empty trace fetches no cache line")

#eval checkMisses ⟨8, 4, by decide, by decide⟩ ⟨8, 0⟩

-- A misaligned thirty-five-word buffer spans three lines of sixteen words. Starting
-- with head at the last slot and sixteen occupied slots, interleave *both* cursors for
-- more than two full circuits. With two lines the proved bound is 32 on 144 operations.
private def largeStart : State 35 := ⟨34, 16⟩
private def manyOps : List Op := (List.replicate 72 [.dequeue, .enqueue]).flatten
private def wide : IdealCache.Config := ⟨32, 16, by decide, by decide⟩

private theorem alternating_counts (n : ℕ) :
    let os := (List.replicate n [Op.dequeue, Op.enqueue]).flatten
    os.length = 2 * n ∧ os.count .dequeue = n ∧ os.count .enqueue = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
      List.length_cons, List.count_cons_self,
      List.count_cons_of_ne (by decide : Op.dequeue ≠ .enqueue),
      List.count_cons_of_ne (by decide : Op.enqueue ≠ .dequeue)]
    exact ⟨by rw [ih.1]; omega, congrArg Nat.succ ih.2.1, congrArg Nat.succ ih.2.2⟩

example (xs : List ℕ) (h : addresses 7 largeStart manyOps = some xs) : wide.cacheMisses xs ≤ 32 := by
  have count := alternating_counts 72
  change manyOps.length = 144 ∧ manyOps.count .dequeue = 72 ∧ manyOps.count .enqueue = 72 at count
  have bound := cacheMisses_le_cursor_counts wide (by decide) h
  rw [count.2.1, count.2.2] at bound; exact bound

-- Independently check the cold optimal miss counts, not just the loose upper bound.
-- Three lines hold the whole buffer; one cannot keep both cursor lines simultaneously.
private meta def checkInterleaved (xs : Option (List ℕ)) : IO Unit := do
  let some ys := xs | throw (IO.userError "expected a legal 144-access trace")
  unless ys.take 6 == [41, 22, 7, 23, 8, 24] do
    throw (IO.userError "incorrect interleaving or wrap")
  for (cfg, expected) in
      [((⟨16, 16, by decide, by decide⟩ : IdealCache.Config), 142),
       (⟨32, 16, by decide, by decide⟩, 13), (⟨48, 16, by decide, by decide⟩, 3)] do
    unless cfg.cacheMisses ys == expected do throw (IO.userError "unexpected cold miss count")

#eval checkInterleaved (addresses 7 ⟨34, 16⟩ (slots := 35)
  (List.replicate 72 [Op.dequeue, Op.enqueue]).flatten)

end Cslib.Algorithms.Lean.CircularQueueCacheTest
