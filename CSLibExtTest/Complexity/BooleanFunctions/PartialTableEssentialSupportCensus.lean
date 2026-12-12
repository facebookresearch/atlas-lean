/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PartialTableEssentialSupportCensus
public meta import CSLibExt.Complexity.BooleanFunctions.PartialTableEssentialSupportCensus

open JuntaFill
example : view ({true} : Finset Bool) id=view {true} (fun _ => true) := by
  funext i; have h := Finset.mem_singleton.mp i.property; exact h
example : view ({false} : Finset Bool) id≠view {false} (fun _ => true) := by
  intro h; have e := congrFun h ⟨false,by simp⟩; contradiction
