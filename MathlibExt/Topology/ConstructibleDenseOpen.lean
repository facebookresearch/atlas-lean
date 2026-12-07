/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober

/-!
# Constructible sets contain dense open subsets of their closures

* `Topology.IsConstructible.exists_isOpen_inter_closure_subset_and_dense`: in a noetherian
  quasi-sober space, a constructible set `H` contains `W ∩ closure H` for an open `W` with
  `W ∩ closure H` dense in `closure H`.

At every point `η`, a constructible set or its complement contains a neighbourhood of `η` in the
closure of `η` (by induction on constructible sets). Write `closure H` as an irredundant finite
union of irreducible closed sets; their generic points lie in `H`, and removing the other pieces
from such neighbourhoods gives `W`.

Main's `IsIrreducible.exists_isOpen_dense_subset_iff` (Stacks project, Tag 005K) treats finite
unions of locally closed subsets of an irreducible closed set; a constructible set does not come
with such a decomposition here, so the argument works with generic points instead.
-/

@[expose] public section

open Topology

variable {X : Type*} [TopologicalSpace X]

-- At every point `η`, a constructible set or its complement contains a neighbourhood of `η` in
-- the closure of `η`.
private lemma Topology.IsConstructible.exists_nhds_closure_singleton {s : Set X}
    (hs : IsConstructible s) (η : X) : (η ∈ s → ∃ U, IsOpen U ∧ η ∈ U ∧ U ∩ closure {η} ⊆ s) ∧
      (η ∉ s → ∃ U, IsOpen U ∧ η ∈ U ∧ U ∩ closure {η} ⊆ sᶜ) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    refine ⟨fun h => ⟨U, hU, h, Set.inter_subset_left⟩, fun h => ⟨Set.univ, isOpen_univ,
      trivial, ?_⟩⟩
    rw [Set.univ_inter]
    exact (closure_minimal (Set.singleton_subset_iff.2 h) hU.isClosed_compl)
  | union s _ t _ hs' ht' =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · obtain ⟨U, hU, hηU, hUs⟩ := hs'.1 h
        exact ⟨U, hU, hηU, hUs.trans Set.subset_union_left⟩
      · obtain ⟨U, hU, hηU, hUs⟩ := ht'.1 h
        exact ⟨U, hU, hηU, hUs.trans Set.subset_union_right⟩
    · rw [Set.mem_union, not_or] at h
      obtain ⟨U, hU, hηU, hUs⟩ := hs'.2 h.1
      obtain ⟨V, hV, hηV, hVt⟩ := ht'.2 h.2
      refine ⟨U ∩ V, hU.inter hV, ⟨hηU, hηV⟩, fun x hx => ?_⟩
      rw [Set.compl_union]
      exact ⟨hUs ⟨hx.1.1, hx.2⟩, hVt ⟨hx.1.2, hx.2⟩⟩
  | compl s _ hs' =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact hs'.2 h
    · rw [compl_compl]
      exact hs'.1 (Set.notMem_compl_iff.1 h)

/-- **A constructible set contains a dense open subset of its closure.** In a noetherian
quasi-sober topological space, a constructible set `H` contains `W ∩ closure H` for some open `W`
such that `W ∩ closure H` is dense in `closure H`. -/
theorem Topology.IsConstructible.exists_isOpen_inter_closure_subset_and_dense
    [TopologicalSpace.NoetherianSpace X] [QuasiSober X] {H : Set X} (hH : IsConstructible H) :
    ∃ W : Set X, IsOpen W ∧ W ∩ closure H ⊆ H ∧ closure H ⊆ closure (W ∩ closure H) := by
  classical
  -- an irredundant decomposition of `closure H` into irreducible closed sets
  have hex : ∃ n, ∃ S : Finset (Set X), S.card = n ∧ (∀ k ∈ S, IsIrreducible k ∧ IsClosed k) ∧
      closure H = ⋃ k ∈ S, k := by
    obtain ⟨S, hS, hSH⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finset_irreducible ⟨closure H, isClosed_closure⟩
    refine ⟨_, S.image (fun k : TopologicalSpace.Closeds X => (k : Set X)), rfl, ?_, ?_⟩
    · intro k hk
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨hS ⟨c, hc⟩, c.isClosed⟩
    · have := congrArg (fun c : TopologicalSpace.Closeds X => (c : Set X)) hSH
      simpa [Finset.sup_id_eq_sSup, TopologicalSpace.Closeds.coe_finset_sup,
        TopologicalSpace.Closeds.isClosed, IsClosed.closure_eq] using this
  obtain ⟨S, hcard, hS, hSH⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset (Set X), (∀ k ∈ T, IsIrreducible k ∧ IsClosed k) →
      closure H = ⋃ k ∈ T, k → Nat.find hex ≤ T.card := fun T hT hTH =>
    Nat.find_min' hex ⟨T, rfl, hT, hTH⟩
  choose η hη using fun k (hk : k ∈ S) => QuasiSober.sober (hS k hk).1 (hS k hk).2
  -- the complement `O k` of the other pieces is open
  let O : Set X → Set X := fun k => (⋃ k' ∈ S.erase k, k')ᶜ
  have hO (k : Set X) : IsOpen (O k) :=
    (isClosed_biUnion_finset fun k' hk' => (hS k' (Finset.mem_of_mem_erase hk')).2).isOpen_compl
  have hOk {k x} (hk : k ∈ S) (hx : x ∈ closure H) (hxO : x ∈ O k) : x ∈ k := by
    rw [hSH, Set.mem_iUnion₂] at hx
    obtain ⟨k', hk', hxk'⟩ := hx
    by_cases h : k' = k
    · exact h ▸ hxk'
    · exact absurd (Set.mem_biUnion (Finset.mem_erase.2 ⟨h, hk'⟩) hxk') hxO
  -- by minimality, the generic point of a piece lies in no other piece
  have hηO (k : Set X) (hk : k ∈ S) : η k hk ∈ O k := by
    simp only [O, Set.mem_compl_iff, Set.mem_iUnion₂, not_exists]
    intro k' hk' hmem
    have hsub : k ⊆ k' := (hη k hk).def ▸
      closure_minimal (Set.singleton_subset_iff.2 hmem) (hS k' (Finset.mem_of_mem_erase hk')).2
    have := hmin (S.erase k) (fun j hj => hS j (Finset.mem_of_mem_erase hj)) (by
      rw [hSH]
      refine Set.Subset.antisymm (Set.iUnion₂_subset fun j hj => ?_)
        (Set.biUnion_subset_biUnion_left fun j hj => Finset.mem_of_mem_erase hj)
      by_cases hjk : j = k
      · exact hjk ▸ hsub.trans (Set.subset_biUnion_of_mem (u := id) hk')
      · exact Set.subset_biUnion_of_mem (u := id) (Finset.mem_erase.2 ⟨hjk, hj⟩))
    rw [← hcard] at this
    exact absurd this (not_le.2 (Finset.card_erase_lt_of_mem hk))
  have hηcl (k : Set X) (hk : k ∈ S) : η k hk ∈ closure H := by
    rw [hSH]
    exact Set.mem_biUnion hk (hη k hk).mem
  -- the generic points lie in `H`
  have hηH (k : Set X) (hk : k ∈ S) : η k hk ∈ H := by
    by_contra hn
    obtain ⟨U, hU, hηU, hUk⟩ := (Topology.IsConstructible.exists_nhds_closure_singleton hH _).2 hn
    rw [(hη k hk).def] at hUk
    obtain ⟨x, ⟨hxU, hxO⟩, hxH⟩ := mem_closure_iff.1 (hηcl k hk) _ (hU.inter (hO k))
      ⟨hηU, hηO k hk⟩
    exact hUk ⟨hxU, hOk hk (subset_closure hxH) hxO⟩ hxH
  choose U hU hηU hUk using fun k hk =>
    (Topology.IsConstructible.exists_nhds_closure_singleton hH (η k hk)).1 (hηH k hk)
  refine ⟨⋃ (k) (hk : k ∈ S), U k hk ∩ O k,
    isOpen_iUnion fun k => isOpen_iUnion fun hk => (hU k hk).inter (hO k),
    fun x ⟨hxW, hxH⟩ => ?_, ?_⟩
  · obtain ⟨k, hk, hxU, hxO⟩ := Set.mem_iUnion₂.1 hxW
    have hxk : x ∈ closure {η k hk} := by
      rw [(hη k hk).def]
      exact hOk hk hxH hxO
    exact hUk k hk ⟨hxU, hxk⟩
  · nth_rewrite 1 [hSH]
    refine Set.iUnion₂_subset fun k hk => ?_
    rw [← (hη k hk).def]
    exact closure_mono (Set.singleton_subset_iff.2
      ⟨Set.mem_iUnion₂.2 ⟨k, hk, hηU k hk, hηO k hk⟩, hηcl k hk⟩)
