/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.DisjunctColumns

open MathlibExt.Combinatorics.Coding.DisjunctColumns Finset

-- The three two-element subsets of a three-element set are 1-disjunct, not 2-disjunct.
private def sets (j : Fin 3) : Finset (Fin 3) := univ.erase j

example : IsDisjunct sets 1 := isDisjunct_of_inter_card_le sets (a := 1) (w := 2)
  (by decide +kernel) (by decide +kernel) (by decide)

example : ¬ IsDisjunct sets 2 := by
  intro h
  have hh := h ({0, 1} : Finset (Fin 3)) (by decide) 2 (by decide)
  exact (by decide +kernel : ¬ ∃ i ∈ sets 2, ∀ k ∈ ({0, 1} : Finset (Fin 3)), i ∉ sets k) hh

-- One-hot columns of the ternary repetition code are disjoint, so zero overlap is harmless.
example : IsDisjunct (fun j : Fin 3 ↦ univ.image (fun i : Fin 3 ↦ (i, j))) 2 :=
  isDisjunct_code_graphs (fun j _ ↦ j) (D := 3) (by decide +kernel) (by decide)
