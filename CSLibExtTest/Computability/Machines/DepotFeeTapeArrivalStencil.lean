/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.DepotFeeTapeArrivalStencil
public meta import CSLibExt.Computability.Machines.DepotFeeTapeArrivalStencil

open DepotFee
#guard save [(0,3),(1,4)] 0 1 == 4
#guard save [(0,3)] 0 1 == save [(1,4)] 0 1 && save [(0,3)] 1 1 != save [(1,4)] 1 1
-- Even the complete central curve aliases two batches; the two side readings distinguish them.
example (t : Nat) : save [(3,4)] 3 t=save [(4,5)] 3 t := (localize [] [] 3 0).2.2 4 t
