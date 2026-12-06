/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Inserting a vertex into a directed path

Let `p 0 → p 1 → ⋯ → p (m - 1)` be a sequence of vertices in a digraph and let `x` be a vertex.
If the number of indices `i` with an arc `p i → x` plus the number of indices `i` with an arc
`x → p i` is at least `m + 2`, then some consecutive pair satisfies `p i → x → p (i + 1)`, so `x`
can be inserted between them. This is the counting step behind the Bondy–Thomassen path and cycle
insertion arguments.

The proof is a shifted pigeonhole argument on `Fin m`: the successors of the in-neighbour indices
and the out-neighbour indices cannot be disjoint.

## Main results

* `Digraph.exists_adj_adj_succ_of_card_add_card`: the insertion point exists.
-/

@[expose] public section

open Finset

namespace Digraph

/-- Shifted pigeonhole on `Fin m`: if `#A + #B ≥ m + 2`, then some `i ∈ B` with `i + 1 < m` has its
successor `i + 1` in `A`. -/
private lemma exists_mem_succ_mem_of_card_add_card {m : ℕ} (hm : 2 ≤ m) (A B : Finset (Fin m))
    (h : m + 2 ≤ #A + #B) :
    ∃ (i : Fin m) (hi : i.val + 1 < m), i ∈ B ∧ (⟨i.val + 1, hi⟩ : Fin m) ∈ A := by
  by_contra h_neg
  push Not at h_neg
  set B' := B.filter (fun i : Fin m => i.val + 1 < m) with hB'_def
  set f := (fun i : Fin m => if h : i.val + 1 < m then (⟨i.val + 1, h⟩ : Fin m) else i) with hf_def
  set succImg := B'.image f with hSuccImg_def
  have h_disj : Disjoint succImg A := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    simp only [hSuccImg_def, Finset.mem_image, Finset.mem_filter, hB'_def] at hx
    obtain ⟨i, ⟨hiB, hi_lt⟩, hx_eq⟩ := hx
    simp only [hf_def, hi_lt, ↓reduceDIte] at hx_eq
    have := h_neg i hi_lt hiB
    rw [← hx_eq] at hxA
    exact this hxA
  have h_inj : Set.InjOn f ↑B' := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, hB'_def] at ha hb
    simp only [hf_def, ha.2, hb.2, ↓reduceDIte, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)
  have h_card_img : #succImg = #B' :=
    Finset.card_image_of_injOn h_inj
  have h_sum_le : #succImg + #A ≤ m := by
    have h1 := Finset.card_union_of_disjoint h_disj
    have h2 := Finset.card_le_univ (succImg ∪ A)
    rw [Fintype.card_fin] at h2
    omega
  have h_B'_card : #B - 1 ≤ #B' := by
    suffices hsuff : #(B \ B') ≤ 1 by
      have hunion : B \ B' ∪ B' = B := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
      have hcard : #(B \ B') + #B' = #B := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, hunion]
      omega
    calc #(B \ B')
        ≤ #({(⟨m - 1, by omega⟩ : Fin m)} : Finset (Fin m)) := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [Finset.mem_singleton]
          have hxge : ¬(x.val + 1 < m) := by
            intro hlt; exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, hlt⟩)
          have hxlt := x.isLt
          refine Fin.ext ?_
          change x.val = m - 1
          omega
      _ = 1 := Finset.card_singleton _
  omega

/-- **Path insertion.** Let `p : Fin m → V` list vertices of a digraph `G` (typically a directed
path) and let `x` be a vertex. If the number of indices `i` with `G.Adj (p i) x` plus the number of
indices `i` with `G.Adj x (p i)` is at least `m + 2`, then there is an index `i` with `i + 1 < m`
such that `G.Adj (p i) x` and `G.Adj x (p (i + 1))`, so `x` can be inserted between `p i` and
`p (i + 1)`. -/
theorem exists_adj_adj_succ_of_card_add_card {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) (p : Fin m → V) (x : V)
    (hdeg : m + 2 ≤ #{i | G.Adj (p i) x} + #{i | G.Adj x (p i)}) :
    ∃ (i : Fin m) (hi : i.val + 1 < m), G.Adj (p i) x ∧ G.Adj x (p ⟨i.val + 1, hi⟩) := by
  obtain ⟨i, hi, hiB, hiA⟩ := exists_mem_succ_mem_of_card_add_card hm
    {i | G.Adj x (p i)} {i | G.Adj (p i) x} (by omega)
  exact ⟨i, hi, (Finset.mem_filter.mp hiB).2, (Finset.mem_filter.mp hiA).2⟩

end Digraph
