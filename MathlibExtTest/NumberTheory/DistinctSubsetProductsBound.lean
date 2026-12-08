/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finset.Powerset
import MathlibExt.NumberTheory.DistinctSubsetProductsBound

open scoped BigOperators
open MathlibExt.NumberTheory.DistinctSubsetProductsErdosProblem795Wanted

private theorem primes_and_squares_check :
    ∀ S ∈ ({2, 3, 4, 9} : Finset ℕ).powerset, ∀ T ∈ ({2, 3, 4, 9} : Finset ℕ).powerset,
      (∏ a ∈ S, a) = ∏ a ∈ T, a → S = T := by
  decide

example : HasDistinctSubsetProducts {2, 3, 4, 9} := fun S hS T hT =>
  primes_and_squares_check S (Finset.mem_powerset.mpr hS) T (Finset.mem_powerset.mpr hT)

example : ¬ HasDistinctSubsetProducts {2, 3, 6} := by
  intro h
  have heq : ({2, 3} : Finset ℕ) = {6} := h _ (by decide) _ (by decide) (by decide)
  exact (by decide : ({2, 3} : Finset ℕ) ≠ {6}) heq

example : distinctSubsetProductsBound := distinctSubsetProductsBound_holds
