/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.OmittedTapeWriteSuffixBudgets
public meta import CSLibExt.Computability.Machines.OmittedTapeWriteSuffixBudgets

open DropLog
#guard record (fun _ : Bool => 0) false [(true,1),(false,2),(false,1)] == [2,1,0]
#guard readback (fun _ : Bool => 0) [(false,1),(true,2)] true == 2
