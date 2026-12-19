/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.OrderedTapeIntervalService
public meta import CSLibExt.Computability.Machines.OrderedTapeIntervalService

open TapeService
private def rs : List Request := [⟨2,6,by decide⟩,⟨-1,1,by decide⟩,⟨0,4,by decide⟩]
#guard sweep rs 0 == (3,1)
#guard sweep [] (-2) == (0,-2)
example : IsLeast {c | Route rs 0 (-3) c} 7 := optimum rs 0 (-3)
example : IsLeast {c | Route rs 0 4 c} 6 := optimum rs 0 4
