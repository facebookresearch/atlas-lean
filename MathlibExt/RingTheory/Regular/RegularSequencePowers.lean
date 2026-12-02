/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Powers of regular sequences

Over a Noetherian local ring, taking a common positive power of the entries preserves
regularity. The weakly regular version uses a Noetherian module and entries in the
maximal ideal.

The proofs are adapted from this repository's formalization of Corso, Goto, Huneke,
Polini, and Ulrich's paper *Iterated Socles and Integral Dependence in Regular Rings*
(arXiv:1409.5481) in `FormalizedPapers/RingTheory/CorsoEtAl2014/IteratedSocles/Reduction.lean`.
-/

namespace RingTheory.Sequence

open IsLocalRing

private theorem isWeaklyRegular_cons_pow {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] {x : R} {rs : List R} {n : ℕ}
    (hn : 0 < n) (hmem : ∀ a ∈ x :: rs, a ∈ maximalIdeal R)
    (hreg : IsWeaklyRegular M (x :: rs)) :
    IsWeaklyRegular M (x ^ n :: rs) := by
  have hrot := isWeaklyRegular_of_perm_of_subset_maximalIdeal hreg
    (by simpa using (List.perm_middle (a := x) (l₁ := rs) (l₂ := [])).symm) hmem
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at hrot
  have hnew : IsWeaklyRegular M (rs ++ [x ^ n]) := by
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
    exact ⟨hrot.1, hrot.2.pow n⟩
  apply isWeaklyRegular_of_perm_of_subset_maximalIdeal hnew (by simp)
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hmem a (List.mem_cons_of_mem x ha)
  · rw [List.mem_singleton.mp ha]
    exact Ideal.pow_mem_of_mem _ (hmem x List.mem_cons_self) n hn

/-- Taking a common positive power of the entries of a weakly regular sequence in the
maximal ideal of a local ring preserves weak regularity on a Noetherian module. -/
public protected theorem IsWeaklyRegular.map_pow {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] {rs : List R}
    (hreg : IsWeaklyRegular M rs) {n : ℕ} (hn : 0 < n)
    (hmem : ∀ a ∈ rs, a ∈ maximalIdeal R) :
    IsWeaklyRegular M (rs.map (fun x => x ^ n)) := by
  induction rs generalizing M with
  | nil => exact IsWeaklyRegular.nil R M
  | cons x rs ih =>
      have hp := isWeaklyRegular_cons_pow hn hmem hreg
      rw [isWeaklyRegular_cons_iff] at hp
      apply IsWeaklyRegular.cons hp.1
      exact ih hp.2 (fun a ha => hmem a (List.mem_cons_of_mem x ha))

/-- Taking a common positive power of the entries of a regular sequence over a
Noetherian local ring preserves regularity. -/
public protected theorem IsRegular.map_pow {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {rs : List R} (hreg : IsRegular R rs) {n : ℕ} (hn : 0 < n) :
    IsRegular R (rs.map (fun x => x ^ n)) := by
  have hmem : ∀ a ∈ rs, a ∈ maximalIdeal R := by
    intro a ha
    have hne : Ideal.ofList rs ≠ ⊤ := by
      intro hh
      apply hreg.2
      rw [hh, Submodule.top_smul]
    exact le_maximalIdeal hne (Ideal.subset_span ha)
  apply IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact Ideal.pow_mem_of_mem _ (hmem x hx) n hn
  · exact hreg.1.map_pow hn hmem

end RingTheory.Sequence
