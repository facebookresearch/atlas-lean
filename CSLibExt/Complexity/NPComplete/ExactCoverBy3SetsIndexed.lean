/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup

/-!
# Indexed covers for the canonical exact-cover language

The canonical predicate quantifies over the *values* in a sublist. When the
input repeats a triple, selecting the first slot of each selected list value
produces the equivalent indexed cover without conflating distinct list values.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- **Read a coordinate of an indexed input triple.** Well-formedness proves that the list
entry has exactly three coordinates and each is a ground-set element.

Source: derived here. -/
def tripleAt (i : ExactCoverBy3SetsInstance) (hi : WellFormed i)
    (j : Fin i.2.length) (k : Fin 3) : Fin (3 * i.1) :=
  let row := i.2.get j
  let hr := hi row (List.get_mem _ _)
  let pos := (finCongr hr.1).symm k
  ⟨row.get pos, hr.2.2 _ (List.get_mem _ _)⟩

/-- **The coordinates of a well-formed input triple are distinct.**

Source: derived here. -/
theorem tripleAt_injective (i : ExactCoverBy3SetsInstance) (hi : WellFormed i)
    (j : Fin i.2.length) : Function.Injective (tripleAt i hi j) := by
  intro a b hab
  let row := i.2.get j
  have hr := hi row (List.get_mem _ _)
  let e : Fin 3 ≃ Fin row.length := (finCongr hr.1).symm
  apply e.injective
  apply hr.2.1.injective_get
  exact congrArg Fin.val hab

/-- **Indexed occurrences agree with membership in the decoded list row.**

Source: derived here. -/
theorem mem_row_iff_tripleAt (i : ExactCoverBy3SetsInstance) (hi : WellFormed i)
    (j : Fin i.2.length) (x : Fin (3 * i.1)) : x.val ∈ i.2.get j ↔
      ∃ k : Fin 3, tripleAt i hi j k = x := by
  let row := i.2.get j
  have hr := hi row (List.get_mem _ _)
  let e : Fin row.length ≃ Fin 3 := finCongr hr.1
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hx
    refine ⟨e k, Fin.ext ?_⟩
    change row.get (e.symm (e k)) = x.val
    rw [e.symm_apply_apply]
    exact hk
  · rintro ⟨k, hk⟩
    exact List.mem_iff_get.mpr ⟨e.symm k, congrArg Fin.val hk⟩

private theorem indexedCover_card {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (ht : ∀ j, Function.Injective (triple j)) (B : Finset (Fin m))
    (hB : ∀ x : Fin n, ∃! j, j ∈ B ∧ ∃ k, triple j k = x) : 3 * B.card = n := by
  classical
  let f (p : B × Fin 3) := triple p.1.val p.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨j, k⟩ ⟨l, r⟩ h
      change triple j.val k = triple l.val r at h
      obtain ⟨a, _, ha⟩ := hB (triple l.val r)
      have hj : j.val = a := ha j.val ⟨j.property, k, h⟩
      have hl : l.val = a := ha l.val ⟨l.property, r, rfl⟩
      have he : j = l := Subtype.ext (hj.trans hl.symm)
      subst l
      exact Prod.ext rfl (ht j.val h)
    · intro x
      obtain ⟨j, ⟨hj, k, hk⟩, _⟩ := hB x
      exact ⟨(⟨j, hj⟩, k), hk⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm] using hc

private theorem cover_indices_of_sublist (i : ExactCoverBy3SetsInstance) (hi : WellFormed i)
    (S : List (List ℕ)) (hsub : S.Sublist i.2)
    (hcover : ∀ x < 3 * i.1, ∃! s ∈ S, x ∈ s) :
    ∃ B : Finset (Fin i.2.length), ∀ x : Fin (3 * i.1),
      ∃! j, j ∈ B ∧ ∃ k, tripleAt i hi j k = x := by
  classical
  let B := Finset.univ.filter fun j : Fin i.2.length =>
    i.2.get j ∈ S ∧ i.2.idxOf (i.2.get j) = j.val
  have hB (j : Fin i.2.length) : j ∈ B ↔
      i.2.get j ∈ S ∧ i.2.idxOf (i.2.get j) = j.val := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨B, fun x => ?_⟩
  obtain ⟨s, ⟨hs, hx⟩, hsunique⟩ := hcover x.val x.isLt
  let j : Fin i.2.length := ⟨i.2.idxOf s, List.idxOf_lt_length_of_mem (hsub.subset hs)⟩
  have hj : i.2.get j = s := List.idxOf_get _
  have hjB : j ∈ B := (hB j).mpr ⟨hj.symm ▸ hs, congrArg (fun r => i.2.idxOf r) hj⟩
  refine ⟨j, ⟨hjB, (mem_row_iff_tripleAt i hi j x).mp (hj.symm ▸ hx)⟩, ?_⟩
  rintro l ⟨hl, hk⟩
  obtain ⟨hls, hli⟩ := (hB l).mp hl
  have he : i.2.get l = s := hsunique (i.2.get l)
    ⟨hls, (mem_row_iff_tripleAt i hi l x).mpr hk⟩
  apply Fin.ext
  exact hli.symm.trans (congrArg (fun r => i.2.idxOf r) he)

private theorem sublist_of_cover_indices (i : ExactCoverBy3SetsInstance) (hi : WellFormed i)
    (B : Finset (Fin i.2.length))
    (hB : ∀ x : Fin (3 * i.1), ∃! j, j ∈ B ∧ ∃ k, tripleAt i hi j k = x) :
    ExactCoverBy3SetsFeasible i := by
  classical
  let S := ((List.finRange i.2.length).filter fun j => decide (j ∈ B)).map i.2.get
  have hmem (s : List ℕ) : s ∈ S ↔ ∃ j ∈ B, i.2.get j = s := by
    simp only [S, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  refine ⟨S, ?_, fun x hx => ?_⟩
  · have hf : ((List.finRange i.2.length).filter fun j => decide (j ∈ B)).Sublist
        (List.finRange i.2.length) := List.filter_sublist
    have h := hf.map i.2.get
    rw [← List.ofFn_eq_map, List.ofFn_get] at h
    exact h
  · let v : Fin (3 * i.1) := ⟨x, hx⟩
    obtain ⟨j, ⟨hj, hjx⟩, huniq⟩ := hB v
    refine ⟨i.2.get j, ⟨(hmem _).mpr ⟨j, hj, rfl⟩, (mem_row_iff_tripleAt i hi j v).mpr hjx⟩, ?_⟩
    rintro s ⟨hs, hxs⟩
    obtain ⟨l, hl, rfl⟩ := (hmem s).mp hs
    exact congrArg i.2.get (huniq l ⟨hl, (mem_row_iff_tripleAt i hi l v).mp hxs⟩)

/-- **Equivalent indexed form of the canonical exact-cover predicate.** Repeated input rows
are allowed; a feasible cover always selects exactly the specified number of rows.

Source: derived here. -/
theorem feasible_iff_indexedCover (i : ExactCoverBy3SetsInstance) (hi : WellFormed i) :
    ExactCoverBy3SetsFeasible i ↔ ∃ B : Finset (Fin i.2.length), B.card = i.1 ∧
      ∀ x : Fin (3 * i.1), ∃! j, j ∈ B ∧ ∃ k, tripleAt i hi j k = x := by
  constructor
  · rintro ⟨S, hS, hcover⟩
    obtain ⟨B, hB⟩ := cover_indices_of_sublist i hi S hS hcover
    have h := indexedCover_card (tripleAt i hi) (tripleAt_injective i hi) B hB
    exact ⟨B, by omega, hB⟩
  · rintro ⟨B, _, hB⟩
    exact sublist_of_cover_indices i hi B hB

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
