/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.AsymmetricThresholdSearchBudget
public meta import MathlibExt.Complexity.AsymmetricThresholdSearchBudget

open ThresholdBudget
private def fee (_ : Nat) (b : Bool) := if b then 3 else 1
#guard win {1,2} fee 3 {0,1,2} 4
#guard !(win {1,2} fee 3 {0,1,2} 3)
#guard !(win ∅ fee 2 {0,1} 100)
#guard win ∅ fee 0 ∅ 0
#guard win {1,2} (fun _ _ => 0) 3 {0,1,2} 0
example : ∃ t,Legal {1,2} t ∧ ∀ x ∈ ({0,1,2} : Finset Nat),
    (run fee x t).1=x ∧ (run fee x t).2≤4 := (criterion _ _ _ _).1 (by decide)
