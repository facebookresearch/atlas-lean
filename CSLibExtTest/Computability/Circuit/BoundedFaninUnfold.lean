/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.BoundedFaninUnfold
public meta import CSLibExt.Computability.Circuit.BoundedFaninUnfold

open PathUnfold
private def layers : List (Nat → Gate) := [fun _ => ⟨true,[0,0]⟩,fun _ => ⟨false,[0,1]⟩]
#guard stats (· == 0) (unfoldAt layers 0) == (true,7,2)
#guard stats (fun _ => false) (unfoldAt layers 0) == (false,7,2)
#guard stats (fun _ => true) (unfoldAt [fun _ => ⟨false,[]⟩] 0) == (false,1,1)
