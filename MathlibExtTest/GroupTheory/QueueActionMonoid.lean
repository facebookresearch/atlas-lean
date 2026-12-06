/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.QueueActionMonoid

/-!
# Tests for the monoid of queue actions
-/

open QueueActionMonoid

-- A write appends to a nonempty queue rather than prepending.
example :
    run (some [false, true]) (FreeMonoid.of (Sum.inl false)) = some [false, true, false] := by
  decide

-- On a nonempty queue, both orders give the same tail with the new letter appended.
example :
    run (some [false, true])
      (FreeMonoid.ofList [Sum.inr false, Sum.inl true]) = some [true, true] := by
  decide

example :
    run (some [false, true])
      (FreeMonoid.ofList [Sum.inl true, Sum.inr false]) = some [true, true] := by
  decide

-- A read cannot skip the head, and the next write cannot recover from failure.
example :
    run (some [true, false]) (FreeMonoid.ofList [Sum.inr false, Sum.inl true]) = none := by
  decide

-- The two orders differ on the empty queue when the letters are equal.
example :
    run (some []) (FreeMonoid.of (Sum.inl false) * FreeMonoid.of (Sum.inr false)) = some [] := by
  decide

example :
    run (some []) (FreeMonoid.of (Sum.inr false) * FreeMonoid.of (Sum.inl false)) = none := by
  decide

example :
    ofWord (FreeMonoid.of (Sum.inr false)) * ofWord (FreeMonoid.of (Sum.inl true)) =
      ofWord (FreeMonoid.of (Sum.inl true)) * ofWord (FreeMonoid.of (Sum.inr false)) := by
  simpa only [map_mul] using read_write_comm (by decide : false ≠ true)

example :
    ofWord (FreeMonoid.of (Sum.inl false)) * ofWord (FreeMonoid.of (Sum.inr false)) ≠
      ofWord (FreeMonoid.of (Sum.inr false)) * ofWord (FreeMonoid.of (Sum.inl false)) := by
  simpa only [map_mul] using write_read_ne_read_write false
