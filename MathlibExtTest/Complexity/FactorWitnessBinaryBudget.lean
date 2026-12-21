/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FactorWitnessBinaryBudget
public meta import MathlibExt.Complexity.FactorWitnessBinaryBudget

open FactorBudget
#guard (3*3).size == (3:Nat).size+(3:Nat).size
#guard (4*4).size+1 == (4:Nat).size+(4:Nat).size
example := pair 6 7 (by decide) (by decide)
