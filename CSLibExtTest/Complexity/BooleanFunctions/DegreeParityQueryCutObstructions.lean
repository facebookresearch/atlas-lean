/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.DegreeParityQueryCutObstructions
public meta import CSLibExt.Complexity.BooleanFunctions.DegreeParityQueryCutObstructions

open ParityCut
example : incidence (fun _ : Unit => false) (fun _ => true) () false=1 := by simp [incidence]
example : incidence (fun _ : Unit => false) (fun _ => false) ()=0 := by simp [incidence]
