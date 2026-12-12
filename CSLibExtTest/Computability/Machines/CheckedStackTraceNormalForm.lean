/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.CheckedStackTraceNormalForm
public meta import CSLibExt.Computability.Machines.CheckedStackTraceNormalForm

open StackTraceNF
#guard compile [.pop 3,.push 4,.push 5,.pop 5] == some ([3],[4])
#guard compile [.push 3,.pop 4] == none
#guard run [.pop 3,.push 4] [3,7,8] == some [4,7,8]
