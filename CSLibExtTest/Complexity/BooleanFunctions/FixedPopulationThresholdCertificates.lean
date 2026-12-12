/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.FixedPopulationThresholdCertificates
public meta import CSLibExt.Complexity.BooleanFunctions.FixedPopulationThresholdCertificates

open SliceCert
example : Cert (fun b : Bool => if b then 1 else 0) 1 {true} ∅ {false} := by
  refine ⟨by simp,by decide,?_⟩; intro Y count _ off
  have eq : Y={true} := Finset.eq_of_subset_of_card_le (by
    intro b m; cases b <;> simp_all) count.ge
  simp [eq]
