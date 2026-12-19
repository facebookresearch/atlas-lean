/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseBiasParityAgainstDNF
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := sparse_bias_parity_against_dnf (n := 12) (w := 2) (by decide)

-- At `n = 4` and negative width `w = 0`, the OR of the four variables (each term one positive
-- literal, so total width one) disagrees with odd parity with weighted probability at least `1/8`
-- at bias `1/4`.
example : let D : Finset (Finset (Fin 4) × Finset (Fin 4)) := univ.image fun i => ({i}, ∅)
    let F := fun x : Finset (Fin 4) => ∃ t ∈ D, t.1 ⊆ x ∧ Disjoint t.2 x
    let B := (univ : Finset (Finset (Fin 4))).filter fun x => ¬(F x ↔ Odd x.card)
    (1:ℝ)/8 ≤ ∑ x ∈ B, (1/((4:ℕ):ℝ))^x.card*(1-1/((4:ℕ):ℝ))^(4-x.card) := by
  intro D F B
  exact sparse_bias_parity_against_dnf (n := 4) (w := 0) (by decide) D (by simp [D])
