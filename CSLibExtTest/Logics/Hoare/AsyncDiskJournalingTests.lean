/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Hoare.AsyncDiskJournaling

/-! # Regressions for write-ahead data journaling on the asynchronous disk model -/

set_option autoImplicit false

namespace Cslib.Hoare.AsyncDisk.Journaling.Tests

-- A complete begin/payload/commit fragment is one completed transaction, with its update.
example {Value : Type*} (u : Update Value) :
    scan Value [.begin 1, .payload 1 u, .commit 1] = [(1, [u])] :=
  rfl

-- An unfinished fragment, a payload of another transaction and a commit with no open fragment
-- are ignored, and a new begin record discards the unfinished fragment.
example {Value : Type*} (u : Update Value) :
    scan Value [.begin 1, .payload 1 u] = [] ∧
      scan Value [.begin 1, .payload 2 u, .commit 1] = [] ∧
      scan Value [.begin 1, .payload 1 u, .begin 2, .commit 2] = [(2, [])] :=
  ⟨rfl, rfl, rfl⟩

private def update : Update ℕ := ⟨3, .data, 7⟩

-- A crashed disk whose journal slots `0`, `1` and `2` hold one committed transaction that writes
-- `7` at home address `3`, which still holds `5`.
private def journaled : Disk 4 (Record ℕ) := fun i =>
  if i = 0 then some ⟨.begin 1, ∅⟩
  else if i = 1 then some ⟨.payload 1 update, ∅⟩
  else if i = 2 then some ⟨.commit 1, ∅⟩
  else some ⟨.contents .data 5, ∅⟩

-- Recovery replays the committed update at its home address and keeps the journal records.
example : ((writeAheadDataJournaling 4 ℕ).recover [0, 1, 2] journaled).map
    (fun disk => (read disk 0, read disk 1, read disk 2, read disk 3)) =
      some (some (.begin 1), some (.payload 1 update), some (.commit 1),
        some (.contents .data 7)) := by
  have hok : [0, 1, 2].Nodup ∧ ∀ transaction ∈ [((1 : ℕ), [update])],
      ∀ u ∈ transaction.2, u.home ∉ [0, 1, 2] := by
    decide
  rw [(writeAheadDataJournaling 4 ℕ).recover_spec]
  exact congrArg (Option.map _) (ite_eq_left hok)

-- Recovery rejects a journal that lists an address twice.
example : (writeAheadDataJournaling 4 ℕ).recover [0, 0, 1, 2] journaled = none := by
  have hbad : ¬ ([0, 0, 1, 2].Nodup ∧ ∀ transaction ∈ [((1 : ℕ), [update])],
      ∀ u ∈ transaction.2, u.home ∉ [0, 0, 1, 2]) := by
    decide
  rw [(writeAheadDataJournaling 4 ℕ).recover_spec]
  exact ite_eq_right hbad

end Cslib.Hoare.AsyncDisk.Journaling.Tests
