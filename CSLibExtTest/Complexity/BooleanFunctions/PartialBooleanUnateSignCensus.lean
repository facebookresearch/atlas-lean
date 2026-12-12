/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PartialBooleanUnateSignCensus
public meta import CSLibExt.Complexity.BooleanFunctions.PartialBooleanUnateSignCensus

open UnateSign
example : Below ({true} : Finset Bool) {false} {true} := by unfold Below; decide
example : ¬Below ({true} : Finset Bool) {true} {false} := by unfold Below; decide
