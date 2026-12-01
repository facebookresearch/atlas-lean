/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.SparsePropertyB
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

open Finset MathlibExt.GraphTheory.ErdosProblem1022Wanted

private def mixedFamily : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2, 3}}

-- For this family, the size and strict sparsity bounds work even though one member is not a pair.
private theorem mixedFamily_sparse : (∀ A ∈ mixedFamily, 2 ≤ A.card) ∧
    ∀ X : Finset (Fin 4), X.Nonempty → (mixedFamily.filter (· ⊆ X)).card < X.card := by
  decide

-- Apply the generic criterion on a vertex type other than ℕ.
example : mixedFamily.HasPropertyB :=
  Finset.hasPropertyB_of_card_filter_subset_lt mixedFamily_sparse.1 mixedFamily_sparse.2

-- Colour vertex 1 differently from all the others; both members are bichromatic.
example : ∀ A ∈ mixedFamily, ∃ x ∈ A, ∃ y ∈ A, (x == 1) ≠ (y == 1) := by
  decide

private def triangle : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {2, 0}}

-- The triangle meets the weak bound everywhere, with equality on the full vertex set.
example : (∀ X : Finset (Fin 3), (triangle.filter (· ⊆ X)).card ≤ X.card) ∧
    (triangle.filter (· ⊆ univ)).card = 3 := by
  decide

-- Exhaust all two-colourings of the triangle.
example : ¬ ∃ colour : Fin 3 → Fin 2, ∀ A ∈ triangle, ∃ x ∈ A, ∃ y ∈ A, colour x ≠ colour y := by
  decide

example : pairsOptimumOne := pairsOptimumOne_holds

-- The proved optimum excludes this specific larger sparsity constant.
example : ¬ SparseImpliesPropertyB 2 2 :=
  not_sparseImpliesPropertyB_two_of_one_lt (by norm_num)
