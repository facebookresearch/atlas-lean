/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from fairinternal/formal-math at `306b05307ce5e07e232dc0c0f350c714e8df4107`.
Original formalization by Tsutomu Okano (@toskua) with Meta Muse;
ported with permission.
-/

module

public import Mathlib.Order.Partition.Finpartition

@[expose] public section

open Finset

variable {α : Type*} [DecidableEq α]

namespace Finpartition

/-- For `v ∈ F`, the `atomise` filter for `{v}` keeps exactly the elements of `s` that lie in
`v` and in no other member of `F`. -/
private theorem filter_atomise_singleton_eq_filter {s : Finset α} {F : Finset (Finset α)}
    {v : Finset α} (hv : v ∈ F) :
    (s.filter fun i => ∀ u ∈ F, u ∈ ({v} : Finset (Finset α)) ↔ i ∈ u) =
      s.filter fun i => i ∈ v ∧ ∀ u ∈ F, u ≠ v → i ∉ u := by
  refine filter_congr fun i _ => ⟨fun h => ?_, fun ⟨hiv, h⟩ u hu => ?_⟩
  · refine ⟨(h v hv).mp (mem_singleton_self v), fun u hu huv hiu => huv ?_⟩
    exact mem_singleton.mp ((h u hu).mpr hiu)
  · rw [mem_singleton]
    by_cases huv : u = v
    · subst huv
      simp [hiv]
    · simp [huv, h u hu huv]

private theorem filter_atomise_singleton_eq {s B : Finset α}
    (hB : B ⊆ s) :
    (s.filter fun i =>
      ∀ u ∈ ({B} : Finset (Finset α)),
        u ∈ ({B} : Finset (Finset α)) ↔ i ∈ u) = B := by
  rw [filter_atomise_singleton_eq_filter (mem_singleton_self B)]
  simp [filter_mem_eq_inter, inter_eq_right.mpr hB]

/-- The `atomise` filter for the empty subfamily of `F` is `s` minus the union of `F`. -/
private theorem filter_atomise_empty_eq_sdiff_biUnion (s : Finset α) (F : Finset (Finset α)) :
    (s.filter fun i => ∀ u ∈ F, u ∈ (∅ : Finset (Finset α)) ↔ i ∈ u) = s \ F.biUnion id := by
  ext i
  simp [mem_filter, mem_sdiff, mem_biUnion]

private theorem filter_atomise_empty_eq {s B : Finset α} :
    (s.filter fun i =>
      ∀ u ∈ ({B} : Finset (Finset α)),
        u ∈ (∅ : Finset (Finset α)) ↔ i ∈ u) = s \ B := by
  rw [filter_atomise_empty_eq_sdiff_biUnion, singleton_biUnion, id]

theorem atomise_singleton_parts {s B : Finset α} (hB : B ⊆ s)
    (hBne : B.Nonempty) (hcompl : (s \ B).Nonempty) :
    (atomise s ({B} : Finset (Finset α))).parts = {B, s \ B} := by
  ext t
  simp only [mem_insert, mem_singleton]
  rw [mem_atomise]
  constructor
  · rintro ⟨_, Q, hQsub, hQeq⟩
    have hQcases : Q = ∅ ∨ Q = {B} := by
      rwa [Finset.subset_singleton_iff] at hQsub
    rcases hQcases with rfl | rfl
    · right
      exact hQeq.symm.trans filter_atomise_empty_eq
    · left
      exact hQeq.symm.trans (filter_atomise_singleton_eq hB)
  · intro ht
    rcases ht with h_eq | h_eq
    · rw [h_eq]
      exact ⟨hBne, {B}, Subset.rfl,
        filter_atomise_singleton_eq hB⟩
    · rw [h_eq]
      exact ⟨hcompl, ∅, empty_subset _,
        filter_atomise_empty_eq⟩

private theorem filter_atomise_compl_empty_eq {s B : Finset α} (hB : B ⊆ s) :
    (s.filter fun i =>
      ∀ u ∈ ((s \ B).map
        (⟨singleton, singleton_injective⟩ : α ↪ Finset α)),
        u ∈ (∅ : Finset (Finset α)) ↔ i ∈ u) = B := by
  rw [filter_atomise_empty_eq_sdiff_biUnion, map_eq_image, image_biUnion]
  change s \ (s \ B).biUnion singleton = B
  rw [biUnion_singleton_eq_self, Finset.sdiff_sdiff_eq_self hB]

private theorem filter_atomise_compl_singleton_eq {s B : Finset α} {x : α}
    (hx : x ∈ s \ B) :
    (s.filter fun i =>
      ∀ u ∈ ((s \ B).map
        (⟨singleton, singleton_injective⟩ : α ↪ Finset α)),
        u ∈ ({ {x} } : Finset (Finset α)) ↔ i ∈ u) = {x} := by
  rw [filter_atomise_singleton_eq_filter (v := {x}) (mem_map_of_mem _ hx)]
  ext y
  simp only [mem_filter, mem_singleton]
  refine ⟨fun h => h.2.1, fun hyx => ⟨hyx ▸ (mem_sdiff.mp hx).1, hyx, ?_⟩⟩
  intro u hu hux hyu
  obtain ⟨z, -, rfl⟩ := mem_map.mp hu
  exact hux (congrArg singleton ((mem_singleton.mp hyu).symm.trans hyx))

theorem atomise_compl_singletons_parts {s B : Finset α}
    (hB : B ⊆ s) (hBne : B.Nonempty) :
    (atomise s ((s \ B).map
      (⟨singleton, singleton_injective⟩ : α ↪ Finset α))).parts =
      insert B ((s \ B).map
        (⟨singleton, singleton_injective⟩ : α ↪ Finset α)) := by
  set C := s \ B
  set F := C.map (⟨singleton, singleton_injective⟩ : α ↪ Finset α)
  ext t
  rw [mem_atomise]
  constructor
  · rintro ⟨htNe, Q, hQsub, hQeq⟩
    have hQmemF : ∀ u ∈ Q, u ∈ F := fun u hu => hQsub hu
    have hExists : ∃ i, i ∈ s ∧ ∀ u ∈ F, (u ∈ Q ↔ i ∈ u) := by
      have hNe : (s.filter fun i => ∀ u ∈ F, u ∈ Q ↔ i ∈ u).Nonempty := by
        rw [hQeq]
        exact htNe
      obtain ⟨i, hi⟩ := hNe
      rw [mem_filter] at hi
      exact ⟨i, hi.1, hi.2⟩
    obtain ⟨i, hiS, hiCond⟩ := hExists
    have hQsmall : ∀ u1 ∈ Q, ∀ u2 ∈ Q, u1 = u2 := by
      intro u1 hu1 u2 hu2
      have h1 : i ∈ u1 := (hiCond u1 (hQmemF u1 hu1)).mp hu1
      have h2 : i ∈ u2 := (hiCond u2 (hQmemF u2 hu2)).mp hu2
      have hF1 : u1 ∈ F := hQmemF u1 hu1
      have hF2 : u2 ∈ F := hQmemF u2 hu2
      rw [mem_map] at hF1 hF2
      obtain ⟨y1, _, rfl⟩ := hF1
      obtain ⟨y2, _, rfl⟩ := hF2
      have hy1 : i = y1 := mem_singleton.mp h1
      have hy2 : i = y2 := mem_singleton.mp h2
      have hyEq : y1 = y2 := hy1.symm.trans hy2
      rw [hyEq]
    have hQcard : Q = ∅ ∨ ∃ x, Q = { {x} } ∧ x ∈ C := by
      by_cases hQempty : Q = ∅
      · left; exact hQempty
      · right
        have hQne : Q.Nonempty := by
          rw [nonempty_iff_ne_empty]
          exact hQempty
        obtain ⟨u, hu⟩ := hQne
        have huF : u ∈ F := hQsub hu
        rw [mem_map] at huF
        obtain ⟨x, hxC, hxEq⟩ := huF
        subst hxEq
        refine ⟨x, ?_, hxC⟩
        ext v
        simp only [mem_singleton]
        constructor
        · intro hv
          have := hQsmall v hv {x} hu
          exact this
        · intro hEq
          rw [hEq]
          exact hu
    rcases hQcard with hQempty | ⟨x, hQx, hxC⟩
    · have hBEq : (s.filter fun i => ∀ u ∈ F, u ∈ (∅ : Finset (Finset α)) ↔ i ∈ u) = B :=
        filter_atomise_compl_empty_eq hB
      have hTEq : t = B := by
        calc t = (s.filter fun i => ∀ u ∈ F, u ∈ Q ↔ i ∈ u) := hQeq.symm
          _ = (s.filter fun i => ∀ u ∈ F, u ∈ (∅ : Finset (Finset α)) ↔ i ∈ u) := by
              rw [hQempty]
          _ = B := hBEq
      rw [hTEq]
      exact mem_insert.mpr (Or.inl rfl)
    · have hFilterSingle :
          (s.filter fun i => ∀ u ∈ F, u ∈ ({ {x} } : Finset (Finset α)) ↔ i ∈ u) = {x} :=
        filter_atomise_compl_singleton_eq hxC
      have hTEq : t = {x} := by
        calc t = (s.filter fun i => ∀ u ∈ F, u ∈ Q ↔ i ∈ u) := hQeq.symm
          _ = (s.filter fun i => ∀ u ∈ F, u ∈ ({ {x} } : Finset (Finset α)) ↔ i ∈ u) := by
              rw [hQx]
          _ = {x} := hFilterSingle
      rw [hTEq]
      have hMem : ({x} : Finset α) ∈ F := by
        rw [mem_map]
        exact ⟨x, hxC, rfl⟩
      exact mem_insert.mpr (Or.inr hMem)
  · intro ht
    rw [mem_insert] at ht
    rcases ht with hEq | hMap
    · rw [hEq]
      refine ⟨hBne, ∅, empty_subset _, ?_⟩
      exact filter_atomise_compl_empty_eq hB
    · rw [mem_map] at hMap
      obtain ⟨x, hxC, hxEq⟩ := hMap
      have hEqT : t = {x} := by
        have hEmb : (⟨singleton, singleton_injective⟩ : α ↪ Finset α) x = {x} := rfl
        calc t = (⟨singleton, singleton_injective⟩ : α ↪ Finset α) x := hxEq.symm
          _ = {x} := hEmb
      rw [hEqT]
      have hSingNe : ({x} : Finset α).Nonempty := ⟨x, mem_singleton_self x⟩
      refine ⟨hSingNe, { {x} }, ?_, ?_⟩
      · intro v hv
        rw [mem_singleton] at hv
        rw [hv]
        rw [mem_map]
        exact ⟨x, hxC, rfl⟩
      · exact filter_atomise_compl_singleton_eq hxC

end Finpartition
