/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ConstantWindowRunInventoryInverse
public meta import MathlibExt.Combinatorics.Words.ConstantWindowRunInventoryInverse

open RunInventory
#guard windows false 2 [(false,3),(true,1),(false,2)] == 3
#guard windows false 3 [(false,3),(true,1),(false,2)] == 1
