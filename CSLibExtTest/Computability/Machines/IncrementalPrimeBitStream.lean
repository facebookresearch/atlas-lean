/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.IncrementalPrimeBitStream
public meta import CSLibExt.Computability.Machines.IncrementalPrimeBitStream

open PrimeStream
#guard bitsOut 8 == [true,true,false,true,false,true,false,false]
#guard (table 4).contains (3,0)
#guard (table 5).contains (3,1)
