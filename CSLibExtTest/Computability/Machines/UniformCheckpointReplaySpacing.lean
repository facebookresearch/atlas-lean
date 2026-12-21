/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.UniformCheckpointReplaySpacing
public meta import CSLibExt.Computability.Machines.UniformCheckpointReplaySpacing

open ReplaySpacing
#guard (Finset.univ : Finset (Fin 3)).sum (fun i => work (layout 2 2 i)) == 7
#guard work 1 == 0
#guard work 4+work 2+work 2 > work 3+work 3+work 2
