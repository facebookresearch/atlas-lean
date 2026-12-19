/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.CensoredRecencyWordInventory
public meta import MathlibExt.Combinatorics.Words.CensoredRecencyWordInventory

open RecencyWord
#guard ways 3 1 [none,none,none] 0 0 2 == 6
#guard ways 3 1 [none,none,none] 0 0 3 == 6
#guard ways 3 0 [none,some 0] 0 0 1 == 0
