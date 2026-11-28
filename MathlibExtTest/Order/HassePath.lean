/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.HassePath
import Mathlib.Tactic

/-!
# Tests for Hasse paths and maximal chains

On the chain `Fin 3`: `[0, 1, 2]` is its only Hasse path, as it has a single maximal chain; a list
that skips an element is not a Hasse path.
-/

@[expose] public section

namespace MathlibExtTest.Order.HassePath

/-- `[0, 1, 2]` is a directed path from `⊥` to `⊤` in the Hasse diagram of `Fin 3`. -/
example : [(0 : Fin 3), 1, 2] ∈ hassePaths (Fin 3) := by
  refine ⟨?_, rfl, rfl⟩
  simp [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

/-- Skipping `1` is not a Hasse path: `2` does not cover `0`. -/
example : [(0 : Fin 3), 2] ∉ hassePaths (Fin 3) := by
  rintro ⟨h, -, -⟩
  simp [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at h

/-- A chain has a single maximal chain, hence a single Hasse path. -/
example : Nat.card (hassePaths (Fin 3)) = 1 := by
  rw [← Nat.card_congr Flag.equivHassePaths, Nat.card_unique]

/-- The vertices of the Hasse path of a maximal chain are its elements. -/
example (s : Flag (Fin 3)) (x : Fin 3) : x ∈ (Flag.equivHassePaths s).1 ↔ x ∈ s :=
  Flag.mem_equivHassePaths

end MathlibExtTest.Order.HassePath
