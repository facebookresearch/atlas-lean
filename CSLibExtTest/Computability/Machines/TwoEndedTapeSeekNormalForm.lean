/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoEndedTapeSeekNormalForm
public meta import CSLibExt.Computability.Machines.TwoEndedTapeSeekNormalForm

open SeekForm
#guard compress 0 3 [(1,4),(2,5)] == .gate 2 3
#guard compress 0 3 [(5,9),(1,2)] == .hinge 3 2 5
