/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SignedGridEntropyCover

open InformationTheory Finset

-- The full signed grid contains both signs of the unit vector at unit budget.
example : ∃ C : Finset (Fin 1 → ℤ), C.card ≤ 3 ∧ (fun _ => 1) ∈ C ∧ (fun _ => -1) ∈ C := by
  obtain ⟨C, h, mem, _⟩ := signed_grid_entropy_cover 1 1 (by decide)
  exact ⟨C, by simpa using h, (mem _).mpr (by simp), (mem _).mpr (by simp)⟩
