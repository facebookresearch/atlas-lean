/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TribesCNFSize

open MathlibExt.Complexity.BooleanFormula Finset
open scoped BigOperators

-- Two tribes of width three cannot be represented by only eight clauses.
example (C : Finset (Finset ((Fin 2 × Fin 3) × Bool)))
    (h : ∀ x : (Fin 2 × Fin 3) → Bool, (∀ c ∈ C, ∃ l ∈ c, x l.1 = l.2) ↔
      ∃ j, ∀ i, x (j,i) = true) : 9 ≤ C.card := (tribes_minimum_clause_count 3 2).1 C h
