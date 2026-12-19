/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SymmetricTableMinimumQueryLeaves
public meta import CSLibExt.Complexity.BooleanFunctions.SymmetricTableMinimumQueryLeaves

open WeightLeaves
#guard optimum (fun i => decide (i≥2)) 0 3 == 6
#guard optimum (fun i => decide (i%2=0)) 0 3 == 8
#guard optimum (fun _ => false) 7 4 == 1
open StatMech.OSSS
example : ∃ t : DecisionTree (Fin 3),
    (∀ X : Finset (Fin 3),t.eval (fun i => decide (i ∈ X))=decide (X.card≥2)) ∧ leaves t=6 := by
  obtain ⟨t,ok,size⟩ := (minimum (fun i => decide (i≥2)) 0 (Finset.univ : Finset (Fin 3)) ∅
    (by simp)).1
  refine ⟨t,fun X => by simpa using ok X (Finset.subset_univ _),?_⟩
  apply size.trans; change optimum (fun i => decide (i≥2)) 0 3=6; decide
