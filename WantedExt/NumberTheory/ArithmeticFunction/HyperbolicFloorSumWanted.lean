/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.HyperbolicFloorSumAdditive
public import MathlibExt.NumberTheory.ArithmeticFunction.HyperbolicFloorSumAsymptotic

/-!
# Hyperbolic sums of arithmetic functions at the integer part (forwarding module)

All `theorem_wanted` declarations originally stated here have been proved and moved to
`MathlibExt.NumberTheory.ArithmeticFunction.HyperbolicFloorSum*`. This module publicly re-exports
both `HyperbolicFloorSumAsymptotic` and `HyperbolicFloorSumAdditive` (which in turn re-export
`HyperbolicFloorSum`) to preserve the import path.
-/
