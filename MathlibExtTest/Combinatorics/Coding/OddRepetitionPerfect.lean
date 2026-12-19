/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.OddRepetitionPerfect

-- All 32 binary words are accounted for by the two radius-two balls.
example : 2 * (∑ j ∈ Finset.range 3, (5 : ℕ).choose j) = 32 := Hamming.repetition_sphere_packing_eq 2

-- Two zero bits and two one bits give a midpoint at even length. The radius-one
-- balls miss it, and the radius-two balls both contain it.
example : let y (i : Fin 4) := decide (i.val < 2)
    (∀ b : Bool, y ∉ Hamming.ball (fun _ ↦ b) 1) ∧
      (∀ b : Bool, y ∈ Hamming.ball (fun _ ↦ b) 2) := by decide +kernel
