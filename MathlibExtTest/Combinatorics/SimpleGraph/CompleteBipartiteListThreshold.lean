/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CompleteBipartiteListThreshold
import Mathlib.Data.Fin.VecNotation

open SimpleGraph Finset

-- Right lists of lengths two and three have threshold six, not four or nine.
example : let d : Fin 2 → ℕ := ![2, 3]
    (completeBipartiteGraph (Fin 5) (Fin 2)).IsListColorableWith (Sum.elim (fun _ => 2) d) ∧
    ¬(completeBipartiteGraph (Fin 6) (Fin 2)).IsListColorableWith (Sum.elim (fun _ => 2) d) := by
  intro d
  have hd : ∀ i, 0 < d i := by decide
  rw [completeBipartite_listColorableWith_iff d hd, completeBipartite_listColorableWith_iff d hd]
  decide

-- Specializing the asymmetric statement gives the ordinary ATLAS predicates. With lists of
-- size two the left part can have three vertices, but not four. K₄,₂ has choice number three.
private lemma constant_sizes (n k b : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin b)).IsListColorableWith
      (Sum.elim (fun _ => k) (fun _ => k)) ↔
    (completeBipartiteGraph (Fin n) (Fin b)).IsListColorable k := by
  rw [show (Sum.elim (fun _ : Fin n => k) (fun _ : Fin b => k)) = (fun _ => k) by
    funext v; cases v <;> rfl]
  rfl

example : (completeBipartiteGraph (Fin 3) (Fin 2)).IsListColorable 2 ∧
    (completeBipartiteGraph (Fin 4) (Fin 2)).IsChoiceNumber 3 := by
  have two (n : ℕ) : (completeBipartiteGraph (Fin n) (Fin 2)).IsListColorable 2 ↔ n < 4 := by
    rw [← constant_sizes]
    exact completeBipartite_asymmetricListColorable_iff (by decide : 0 < 2)
  refine ⟨(two 3).mpr (by decide), (constant_sizes 4 3 2).mp ?_, ?_⟩
  · exact completeBipartite_listColorableWith_of_lt (by decide) (fun _ => 3) (by decide)
  · intro r hr hc
    exact (Nat.lt_irrefl 4) ((two 4).mp (hc.mono (by omega)))

-- Non-choosability does not mean every assignment fails. If the right lists share color 1,
-- choosing it twice leaves a color in every two-element left list, even at the threshold.
example (L : Fin 4 → Finset ℕ) (hL : ∀ i, 2 ≤ (L i).card) :
    ∃ c : (completeBipartiteGraph (Fin 4) Bool).Coloring ℕ,
      (∀ i, c (.inl i) ∈ L i) ∧ c (.inr false) = 1 ∧ c (.inr true) = 1 := by
  classical
  have avail (i) : ∃ a ∈ L i, a ≠ 1 := by
    by_contra! all
    have sub : L i ⊆ {1} := fun a ha => mem_singleton.mpr (all a ha)
    have h := card_le_card sub
    simp only [card_singleton] at h; have := hL i; omega
  choose left mem ne using avail
  let c := Coloring.mk (G := completeBipartiteGraph (Fin 4) Bool) (Sum.elim left (fun _ => 1)) (by
    intro a b hab; cases a <;> cases b <;> simp_all [completeBipartiteGraph_adj, ne_comm])
  exact ⟨c, mem, rfl, rfl⟩
