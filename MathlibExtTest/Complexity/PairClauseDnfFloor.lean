/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PairClauseDnfFloor
public meta import MathlibExt.Complexity.PairClauseDnfFloor

open PairTerms
example : paired (fun p : Bool × Bool => p.2) := fun _ => ⟨true,rfl⟩
example : ¬fits [((false,true),false),((false,true),true)] (fun _ => true) := by
  intro h; have := h ((false,true),false) (by simp); contradiction
