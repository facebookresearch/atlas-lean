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

end Cslib.Algorithms.Lean.CircularQueueCacheTest
