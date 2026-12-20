/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.BinaryToUnaryLists
public meta import CSLibExt.Computability.Machines.BinaryToUnaryLists

open BinaryToUnaryLists
#guard (convert [true,false,true] [()] []).2.1.length == 5
#guard (convert [true,false,true] [()] []).2.2 == 12
#guard (convert [false,true] [(),()] [()]).2.1.length == 5
#guard convert [] [()] [] == ([()],[],0)
