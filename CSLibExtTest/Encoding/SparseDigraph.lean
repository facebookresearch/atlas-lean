/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Encoding.SparseDigraph
import Mathlib.Data.Fintype.Perm

open Digraph.SparseEncoding

-- Zero outdegree permits a zero-bit code at any order, even without a separate loop condition.
example (n : ℕ) (S : Set (Digraph (Fin n)))
    (h : ∀ G ∈ S, ∀ v, Digraph.SecondNeighborhood.outDegree G v = 0) :
    Nonempty (S ↪ (Fin 0 → Bool)) :=
  exists_encoding_of_outDegree (d := 0) S (fun G hG v ↦ (h G hG v).le) (by simp)

-- Padding is genuinely by isolated vertices: neither direction can touch an unused label.
example {m n : ℕ} (h : 2 * m ≤ n) (π : Equiv.Perm (Fin m)) (u v : Fin n)
    (hu : 2 * m ≤ u.val) :
    let G := (permutationMatching h (le_refl 1) π).val
    ¬G.Adj u v ∧ ¬G.Adj v u := by
  dsimp only
  rw [permutationMatching_adj_iff, permutationMatching_adj_iff]
  constructor
  · rintro ⟨i, hi, _⟩
    have := i.isLt
    omega
  · rintro ⟨i, _, hi⟩
    have := (π i).isLt
    omega

-- Four bits cannot encode even the degree-one class on nine vertices.
example : ¬Nonempty (Bounded 9 1 ↪ (Fin 4 → Bool)) := by
  rintro ⟨E⟩
  have h : Nat.factorial 4 ≤ 2 ^ 4 := by
    simpa [Fintype.card_perm] using
      Fintype.card_le_of_embedding
        ((permutationMatching (m := 4) (by decide) (le_refl 1)).trans E)
  exact (by decide : ¬(Nat.factorial 4 ≤ 2 ^ 4)) h
