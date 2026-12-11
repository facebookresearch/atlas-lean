/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.HadamardPuncturing

open Cslib.CodingTheory.Hadamard

-- The length bound is attained: on two different coordinate labels some basis message
-- reads the bit at which the labels differ.
example (m : ℕ) : ∀ u v : Fin m → ZMod 2, u ≠ v → ∃ x ∈ code m, x u ≠ x v := by
  intro u v h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  refine ⟨encode (Pi.single j 1), encode_mem_code _, ?_⟩
  simpa [encode_apply, single_dotProduct] using hj

example (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ Module.finrank (ZMod 2) (code m) := by
  rw [finrank_code, card_positions]
