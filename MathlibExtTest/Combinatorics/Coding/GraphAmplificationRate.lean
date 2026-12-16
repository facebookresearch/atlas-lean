/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.GraphAmplificationRate

open Finset Real MathlibExt.Combinatorics.Coding.GraphAmplificationRate

-- Two identical right blocks both read the full binary input, so the codebook still
-- has four words, now occupying two symbols of a four-element alphabet.
example : let C := (univ : Finset (Fin 2 → Bool))
    let C' := C.image (fun x (_ : Fin 2) (j : Fin 2) ↦ x j)
    C'.card = 4 ∧ logb 4 C'.card / 2 = 1 / 2 := by
  intro C C'
  have h := card_and_rate_of_regular_blocks (n := 2) (m := 2) (c := 2) (d := 2)
    (by decide) (by decide) (by decide) (A := Bool) (by decide) (fun _ j ↦ j) (by decide) C
  have hC : C.card = 4 := by decide
  have hc : C'.card = 4 := h.1.trans hC
  refine ⟨hc, ?_⟩
  rw [hc]; norm_num [logb_self_eq_one]
