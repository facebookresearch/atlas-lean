/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Perm.MajorIndex

open MetaMathlibExt Polynomial

-- The empty permutation contributes the constant term.
example : ∑ σ : Equiv.Perm (Fin 0), (X : ℕ[X]) ^ permMaj σ = 1 := by
  simpa using sum_X_pow_permMaj 0

-- Equidistribution does not mean pointwise equality: 132 has one inversion but major index two.
example : let σ := Equiv.swap (1 : Fin 3) 2
    permInversionCount σ = 1 ∧ permMaj σ = 2 := by decide

-- The middle coefficient in degree four counts six permutations for each statistic.
example : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => permMaj σ = 3).card = 6 := by
  rw [← card_permInversionCount_eq_card_permMaj]
  decide
