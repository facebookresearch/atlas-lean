/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ZeroDeletionInversionReadoutInverse
public meta import MathlibExt.Combinatorics.Words.ZeroDeletionInversionReadoutInverse

open EraseInv
#guard (deck [true,false,true,false]).map (fun w => (heights 0 w).sum) == [2,1]
