/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Scheduling.InterchangeableRoomCertificate
public meta import MathlibExt.Combinatorics.Scheduling.InterchangeableRoomCertificate

open RoomCertificate
private def time (i : Fin 5) : Nat := i.val%2
#guard (courses time 0).card == 3
#guard (courses time 7).card == 0
#guard rank time 4 == 2
#guard rank time 3 == 1
example : ¬ ∀ t, (courses time t).card ≤ 2 := fun h => (by decide : ¬ (courses time 0).card ≤ 2) (h 0)
