/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Material declarations and proofs are traced to the immutable upstream files in
provenance/open-conjectures.json. ATLAS adds notices and omits non-license source
prose; source declarations and proofs are unchanged. Historical source labels
below are retained from the source snapshot, not independently reverified.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- Historical source status: open; source adequacy: source_faithful. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import OpenConjectures.NumberTheory.ErdosProblem1192.Statement

@[expose] public section

open Nat Finset Set

namespace OpenConjectures.NumberTheory.ErdosProblem1192



theorem f_r_zero_zero (A : Set ℕ) : f_r A 0 0 = 1 := by
  dsimp [f_r]
  have h : { v : Fin 0 → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = 0 } = { default } := by
    ext v
    simp [eq_iff_true_of_subsingleton]
  rw [h, Set.ncard_singleton]

theorem f_r_empty (r n : ℕ) : f_r ∅ (r + 1) n = 0 := by
  dsimp [f_r]
  have h : { v : Fin (r + 1) → ℕ | (∀ i, v i ∈ (∅ : Set ℕ)) ∧ ∑ i, v i = n } = ∅ := by
    ext v
    simp
  rw [h, Set.ncard_empty]

theorem f_r_singleton_self (n : ℕ) : f_r {n} 1 n = 1 := by
  dsimp [f_r]
  have h : { v : Fin 1 → ℕ | (∀ i, v i ∈ ({n} : Set ℕ)) ∧ ∑ i, v i = n } = { fun _ ↦ n } := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, _⟩
      ext i
      exact h1 i
    · rintro rfl
      refine ⟨fun _ ↦ rfl, ?_⟩
      simp
  rw [h, Set.ncard_singleton]

theorem f_r_no_rep : f_r {0} 1 1 = 0 := by
  dsimp [f_r]
  have h : { v : Fin 1 → ℕ | (∀ i, v i ∈ ({0} : Set ℕ)) ∧ ∑ i, v i = 1 } = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    have h3 : v = fun _ ↦ 0 := by ext i; exact h1 i
    rw [h3] at h2
    revert h2
    simp
  rw [h, Set.ncard_empty]

end OpenConjectures.NumberTheory.ErdosProblem1192
