/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.ScatteredPatternNegativeCertificateBudget
public meta import CSLibExt.Complexity.BooleanFunctions.ScatteredPatternNegativeCertificateBudget

open SafeReveal
example : budget [(false,2),(false,3)] [true] 5 := by simp [budget]
example : ¬budget [(false,2),(false,3)] [true] 4 := by simp [budget]
