/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

/-- **Minimal true inputs give a smallest DNF for a monotone Boolean property.**
Represent an input by the set of its positive bits and a conjunction by two disjoint sets
of required positive and negative bits. For an upward-closed property, the minimal true
inputs generate the whole property as positive conjunctions. Moreover every DNF for it
contains each of those inputs as the positive part of some term; dropping all negative
literals changes no output. Thus even signed terms cannot reduce the minimum term count.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 4.3, p. 107, which asks about monotone DNF representations and
about monotone functions computed using negative literals. The minimum term count, its
description by minimal accepting inputs and the removal of negative literals from consistent
terms are proved here. -/
theorem minimal_accepting_dnf {n : ℕ} (F : Finset (Fin n) → Prop) [DecidablePred F]
    (mono : ∀ {x y}, x ⊆ y → F x → F y) :
    let M := univ.filter (fun x => F x ∧ ∀ y ∈ x.powerset, F y → x ⊆ y)
    (∀ x, F x ↔ ∃ y ∈ M, y ⊆ x) ∧
      ∀ T : Finset (Finset (Fin n) × Finset (Fin n)),
        (∀ t ∈ T, Disjoint t.1 t.2) →
        (∀ x, F x ↔ ∃ t ∈ T, t.1 ⊆ x ∧ Disjoint x t.2) →
        (∀ x, F x ↔ ∃ t ∈ T, t.1 ⊆ x) ∧ M ⊆ T.image Prod.fst ∧ M.card ≤ T.card := by
  intro M
  have spec x : x ∈ M ↔ F x ∧ ∀ y ⊆ x, F y → x ⊆ y := by simp [M]
  refine ⟨?_,?_⟩
  · intro x; constructor
    · intro fx; let D := x.powerset.filter F
      obtain ⟨z,hz,minimal⟩ := D.exists_min_image Finset.card
        ⟨x,by simp [D,fx]⟩
      have zsub := mem_powerset.mp (mem_filter.mp hz).1
      refine ⟨z,(spec z).mpr ⟨(mem_filter.mp hz).2,?_⟩,zsub⟩
      intro y yz fy; have hy : y ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (yz.trans zsub),fy⟩
      exact (eq_of_subset_of_card_le yz (minimal y hy)).ge
    · rintro ⟨y,hy,h⟩; exact mono h ((spec y).mp hy).1
  · intro T valid represents
    have yes t (ht : t ∈ T) : F t.1 := (represents _).mpr ⟨t,ht,Subset.rfl,valid t ht⟩
    have subset : M ⊆ T.image Prod.fst := by
      intro z hz; obtain ⟨fz,minimal⟩ := (spec z).mp hz
      obtain ⟨t,ht,sub,_⟩ := (represents z).mp fz
      exact mem_image.mpr ⟨t,ht,Subset.antisymm sub (minimal _ sub (yes _ ht))⟩
    refine ⟨?_,subset,(card_le_card subset).trans card_image_le⟩
    intro x; constructor
    · intro h; obtain ⟨t,ht,sub,_⟩ := (represents x).mp h; exact ⟨t,ht,sub⟩
    · rintro ⟨t,ht,sub⟩; exact mono sub (yes _ ht)

end MathlibExt.Complexity
