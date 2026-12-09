/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.ConnectedEF1Path
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Tests for connected EF1 allocations on a path

* Additive valuations with nonnegative values are monotone, so three agents with such valuations
  have a connected EF1 allocation.
* Four agents have a connected EF1 allocation, and five agents a connected EF2 allocation, by the
  page theorem.
-/

namespace MathlibExtTest.GameTheory.FairDivision.ConnectedEF1Path

open Finset
open MathlibExt.GameTheory.FairDivision.ConnectedEF1Path

variable {m : ℕ}

-- Additive valuations with nonnegative values are monotone.
theorem monotone_sum (a : Fin m → ℝ) (ha : ∀ g, 0 ≤ a g) :
    Monotone fun S : Finset (Fin m) => ∑ g ∈ S, a g := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg h fun g _ _ => ha g

-- Three agents with additive valuations.
example (a : Fin 3 → Fin m → ℝ) (ha : ∀ i g, 0 ≤ a i g) :
    ∃ A : Fin 3 → Finset (Fin m), (∀ g, ∃! i, g ∈ A i) ∧
      (∀ i, ∃ s t : ℕ, ∀ g : Fin m, g ∈ A i ↔ s ≤ (g : ℕ) ∧ (g : ℕ) < t) ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j,
        (∃ s t : ℕ, ∀ h : Fin m, h ∈ (A j).erase g ↔ s ≤ (h : ℕ) ∧ (h : ℕ) < t) ∧
          ∑ x ∈ (A j).erase g, a i x ≤ ∑ x ∈ A i, a i x :=
  exists_connected_ef1 m (fun i S => ∑ g ∈ S, a i g) fun i => monotone_sum (a i) (ha i)

-- Four agents: connected EF1.
example (v : Fin 4 → Finset (Fin m) → ℝ) (hv : ∀ i, Monotone (v i)) :
    ∃ A : Fin 4 → Finset (Fin m), (∀ g, ∃! i, g ∈ A i) ∧
      (∀ i, ∃ s t : ℕ, ∀ g : Fin m, g ∈ A i ↔ s ≤ (g : ℕ) ∧ (g : ℕ) < t) ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j,
        (∃ s t : ℕ, ∀ h : Fin m, h ∈ (A j).erase g ↔ s ≤ (h : ℕ) ∧ (h : ℕ) < t) ∧
          v i ((A j).erase g) ≤ v i (A i) :=
  (exists_connected_ef1_of_card_le_four_and_ef2 m v hv).1 (by simp)

-- Five agents: connected EF2.
example (v : Fin 5 → Finset (Fin m) → ℝ) (hv : ∀ i, Monotone (v i)) :
    ∃ A : Fin 5 → Finset (Fin m), (∀ g, ∃! i, g ∈ A i) ∧
      (∀ i, ∃ s t : ℕ, ∀ g : Fin m, g ∈ A i ↔ s ≤ (g : ℕ) ∧ (g : ℕ) < t) ∧
      ∀ i j, (A j).card ≤ 1 ∨ ∃ g ∈ A j, ∃ g' ∈ A j, g ≠ g' ∧
        (∃ s t : ℕ, ∀ h : Fin m, h ∈ A j \ {g, g'} ↔ s ≤ (h : ℕ) ∧ (h : ℕ) < t) ∧
          v i (A j \ {g, g'}) ≤ v i (A i) :=
  (exists_connected_ef1_of_card_le_four_and_ef2 m v hv).2

end MathlibExtTest.GameTheory.FairDivision.ConnectedEF1Path
