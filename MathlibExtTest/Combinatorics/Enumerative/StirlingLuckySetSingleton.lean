/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement
import MathlibExt.Combinatorics.Enumerative.StirlingLuckySetComputation

open MetaMathlibExt

private theorem ascending_valid : IsStirlingPermutation 2 ![1, 1, 2, 2] :=
  IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)

private theorem descending_valid : IsStirlingPermutation 2 ![2, 2, 1, 1] :=
  IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)

-- The one-based parking trace is (1, 2, 3, 4); both preferences in the first two slots are 1.
private theorem ascending_lucky : stirlingLuckySet (n := 2) ![1, 1, 2, 2] = {1} :=
  (stirlingLuckySet_of_greedy_assignment ascending_valid ![0, 1, 2, 3] {1}
    (by decide) (by decide)).1

example : ∀ x ∈ Finset.Icc 2 2, ∀ i : Fin 4, i.val + 1 ≤ x → ![1, 1, 2, 2] i < x :=
  by decide

-- The one-based parking trace is (2, 3, 1, 4); the very first preference fails the bound.
example : stirlingLuckySet (n := 2) ![2, 2, 1, 1] = {1, 3} :=
  (stirlingLuckySet_of_greedy_assignment descending_valid ![1, 2, 0, 3] {1, 3}
    (by decide) (by decide)).1

example : ¬ (∀ x ∈ Finset.Icc 2 2, ∀ i : Fin 4, i.val + 1 ≤ x → ![2, 2, 1, 1] i < x) :=
  by decide

example : ∀ x ∈ Finset.Icc 2 2, ∀ i : Fin 4, i.val + 1 ≤ x → ![1, 1, 2, 2] i < x :=
  (stirlingLuckySet_eq_singleton_iff 2 (by decide) _ ascending_valid).mp ascending_lucky
