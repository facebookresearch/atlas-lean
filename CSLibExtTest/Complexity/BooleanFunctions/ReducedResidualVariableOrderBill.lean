/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.ReducedResidualVariableOrderBill
public meta import CSLibExt.Complexity.BooleanFunctions.ReducedResidualVariableOrderBill

open ResidualNodes
example : freeze (fun s : Finset Bool => decide (true ∈ s)) {true} {true} ∅=true := by decide
example : (children (fun s : Finset Bool => decide (true ∈ s)) true).1 ∅=false := by decide
