/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PrefixConditionedDistinctSubsequenceFibers
public meta import MathlibExt.Combinatorics.Words.PrefixConditionedDistinctSubsequenceFibers

open SubwordCone
#guard buckets [false,true,false] == (5,3)
#guard rows [false,true] == (2,1,1,1)
-- Both proposed pairs sum to eight, but only the first lies inside the prefix cone.
example : (∃ v,buckets ([false,true]++v)=(5,3)) ∧ ¬∃ v,buckets ([false,true]++v)=(7,1) := by
  refine ⟨⟨[false],rfl⟩,?_⟩; intro h
  have e := (continuations [false,true] 7 1).1.1 h
  exact (by decide : ¬(Nat.Coprime 7 1 ∧ 1*1<1*7 ∧ 1*7<2*1)) e
