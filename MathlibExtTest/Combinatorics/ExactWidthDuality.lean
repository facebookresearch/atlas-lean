/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ExactWidthDuality

/-! # Boundary and padding tests for exact-width terms -/

open MathlibExt.Combinatorics.ExactWidthDuality

-- A single literal can be padded all the way to the full dimension.
example {n : ℕ} (i : Fin n) : HasExactDNF n (fun x : Fin n → Bool => !(x i)) := by
  apply (cnf_iff_exact_dnf le_rfl (fun x : Fin n → Bool => x i)).mp
  refine ⟨{{(i, true)}}, ?_, ?_⟩
  · simp
    exact Nat.zero_lt_of_lt i.isLt
  · simp

-- The empty clause represents an unsatisfiable CNF even on zero bits.
example : HasExactDNF 0 (fun _ : Fin 0 → Bool => true) := by
  apply (cnf_iff_exact_dnf (le_refl 0) (fun _ => false)).mp
  exact ⟨{∅}, by simp, by simp⟩

-- The dimension restriction is real: above it every family must be empty.
example {n k : ℕ} (hk : n < k) (f : (Fin n → Bool) → Bool) (h : HasExactDNF k f) :
    ∀ x, f x = false := by
  obtain ⟨T, card, ev⟩ := h
  intro x
  apply Bool.eq_false_iff.mpr
  intro hx
  obtain ⟨t, ht, _⟩ := (ev x).mp hx
  have le := Finset.card_le_univ t.1
  rw [card t ht, Fintype.card_fin] at le
  exact hk.not_ge le

-- Output negation swaps directions, even when different edges have different signs.
example {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let E := fun (i : Fin n) (x y : Fin n → Bool) =>
      x i = false ∧ y i = true ∧ ∀ j, j ≠ i → x j = y j
    (∀ i, (∀ x y, E i x y → f x = true → f y = true) ∨
      (∀ x y, E i x y → f y = true → f x = true)) ↔
    (∀ i, (∀ x y, E i x y → (!f x) = true → (!f y) = true) ∨
      (∀ x y, E i x y → (!f y) = true → (!f x) = true)) := by
  intro E
  exact polarity_iff E f
