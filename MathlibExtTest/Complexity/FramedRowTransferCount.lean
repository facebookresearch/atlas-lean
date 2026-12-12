/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FramedRowTransferCount
public meta import MathlibExt.Complexity.FramedRowTransferCount

open TileTransfer
private def palette (_ : Bool) : Colors Bool := ⟨true,true,false,false⟩
#guard ways palette 1 [(true,true),(true,true)] (fun _ => false) (fun _ => false) == 16
#guard ways palette 1 [(false,true)] (fun _ => false) (fun _ => false) == 0
#guard ways palette 0 [] (fun _ => false) (fun _ => true) == 0
