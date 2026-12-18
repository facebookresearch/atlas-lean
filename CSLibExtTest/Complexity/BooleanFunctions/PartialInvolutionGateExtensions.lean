/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PartialInvolutionGateExtensions
public meta import CSLibExt.Complexity.BooleanFunctions.PartialInvolutionGateExtensions

open InvExtend
example : Fits {true} (fun _ => false) (!·) := ⟨fun b => by cases b <;> rfl,by simp⟩
