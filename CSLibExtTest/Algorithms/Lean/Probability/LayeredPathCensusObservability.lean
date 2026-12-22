/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.LayeredPathCensusObservability
public meta import CSLibExt.Algorithms.Lean.Probability.LayeredPathCensusObservability

open PathSplice
example : Closed (fun (p : Bool) (_ : Nat) => p) 3 := by
  intro a b k _ h; change a=b at h; subst b; exact ⟨a,by simp⟩
