/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.MatroidGreedyOrderBasisFibers
public meta import CSLibExt.Algorithms.Lean.Probability.MatroidGreedyOrderBasisFibers

open BasisOrder Finset
example : Ordered (Matroid.freeOn (Set.univ : Set Bool)) univ ∅ [true,false] := by
  simp [Ordered,Ready]
example : ways (Matroid.freeOn (Set.univ : Set Bool)) univ 0 ∅ ∅=1 := by simp [ways]

example : ways (Matroid.freeOn (Set.univ : Set Bool)) univ 2 ∅ {false,true}=2 := by
  classical
  let M := Matroid.freeOn (Set.univ : Set Bool)
  have allReady (S U : Finset Bool) : U.filter (Ready M univ S)=U := by
    exact Finset.filter_true_of_mem (fun i _ => Or.inl (Finset.mem_univ i))
  change ways M univ 2 ∅ {false,true}=2
  simp only [ways,allReady,Finset.mem_univ,ite_true]
  have trim : ({false,true} : Finset Bool).erase true={false} := by ext b; cases b <;> simp
  simp [Finset.sum_insert,trim]
