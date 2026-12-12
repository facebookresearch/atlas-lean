/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.BooleanSpliceMaskFactorBlocks
public meta import CSLibExt.Complexity.BooleanFunctions.BooleanSpliceMaskFactorBlocks

open SpliceBlocks
example : splice ({true} : Finset Bool) {true} {false}={true,false} := by decide
example : ¬Legal ({∅,{false,true}} : Finset (Finset Bool)) {false} := by unfold Legal splice; decide
