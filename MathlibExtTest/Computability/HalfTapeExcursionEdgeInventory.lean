/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.HalfTapeExcursionEdgeInventory
public meta import MathlibExt.Computability.HalfTapeExcursionEdgeInventory

open EdgeTrips Exc
private def route := trip (trip done done) (trip done done)
#guard scan 0 0 (moves route) == (0,2,2)
#guard scan 1 0 (moves route) == (0,1,1)
#guard scan 2 0 (moves route) == (0,0,0)
