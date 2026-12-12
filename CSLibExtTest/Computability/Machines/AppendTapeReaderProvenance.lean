/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.AppendTapeReaderProvenance
public meta import CSLibExt.Computability.Machines.AppendTapeReaderProvenance

open TagStream
private def tick (_ : Unit) (b : Bool) := ((),!b,b)
#guard (run tick 3 () [true]).2 ==
  ([false,true,true],[(true,false,true),(false,true,false),(false,true,false)])
