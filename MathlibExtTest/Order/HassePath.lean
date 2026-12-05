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
that skips an element is not a Hasse path. On the square `Bool × Bool`, which is not a chain, the
two Hasse paths give two different maximal chains.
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

/-- The chain `Fin 3` has a single maximal chain, hence a single Hasse path. -/
example : Nat.card (hassePaths (Fin 3)) = 1 := by
  rw [← Nat.card_congr Flag.equivHassePaths, Nat.card_unique]

/-- The vertices of the Hasse path of a maximal chain are its elements. -/
example (s : Flag (Fin 3)) (x : Fin 3) : x ∈ (Flag.equivHassePaths s).1 ↔ x ∈ s :=
  Flag.mem_equivHassePaths

/-- A square `Bool × Bool`, not a chain: going up the first coordinate first or the second first
gives two Hasse paths, whose maximal chains differ. -/
example : [((false, false) : Bool × Bool), (true, false), (true, true)] ∈ hassePaths (Bool × Bool) ∧
    [((false, false) : Bool × Bool), (false, true), (true, true)] ∈ hassePaths (Bool × Bool) := by
  refine ⟨⟨?_, rfl, rfl⟩, ⟨?_, rfl, rfl⟩⟩ <;> simp [Prod.mk_covBy_mk_iff]

example (h₁ : [((false, false) : Bool × Bool), (true, false), (true, true)] ∈ hassePaths (Bool × Bool))
    (h₂ : [((false, false) : Bool × Bool), (false, true), (true, true)] ∈ hassePaths (Bool × Bool)) :
    Flag.ofHassePath ⟨_, h₁⟩ ≠ Flag.ofHassePath ⟨_, h₂⟩ := by
  intro h
  have : ((false, true) : Bool × Bool) ∈ Flag.ofHassePath ⟨_, h₂⟩ := by
    simp [Flag.mem_ofHassePath]
  rw [← h, Flag.mem_ofHassePath] at this
  simp at this

end MathlibExtTest.Order.HassePath
