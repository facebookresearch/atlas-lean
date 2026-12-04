/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club

import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Pairwise disjoint stationary sets

A well-order with uncountable regular cardinal order type admits a family of pairwise disjoint
stationary sets indexed by the whole order if its proper initial segments all embed in one type
of cardinality smaller than its cofinality. In particular this applies to the initial ordinal of
the successor of any infinite cardinal.

Adapted from the formalization of Saharon Shelah's *On T3-topological space omitting many cardinals*
(arXiv:math/9811177v1) in `FormalizedPapers/Topology/Shelah1998/OmittingCardinals/Existence.lean`.
-/

public section

open Cardinal Function Order Set

universe u

/-- A nonempty well-order of regular cardinal type with no maximum and cofinality other than
`ℵ₀` admits a family of pairwise disjoint stationary subsets indexed by the whole order,
provided all proper initial segments embed in a common type of size below the cofinality. -/
theorem exists_pairwise_disjoint_isStationary_of_Iio_embedding {A B : Type u}
    [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A] [NoMaxOrder A]
    [Nonempty A] [Nonempty B] (hA : Order.cof A ≠ ℵ₀) (hB : #B < Order.cof A)
    (e : ∀ a : A, Iio a ↪ B) :
    ∃ s : A → Set A, (∀ a, IsStationary (s a)) ∧ Pairwise (Disjoint on s) := by
  classical
  let g : A → A → B := fun a b =>
    if h : a < b then e b ⟨a, h⟩ else Classical.choice inferInstance
  have hs (a : A) : ∃ b : B, IsStationary (Ioi a ∩ g a ⁻¹' {b}) := by
    have h : IsStationary (⋃ b : B, Ioi a ∩ g a ⁻¹' {b}) := by
      simpa only [← inter_iUnion, ← preimage_iUnion, iUnion_of_singleton, preimage_univ,
        inter_univ] using (isClub_Ioi a).isStationary hA
    exact (isStationary_iUnion_iff hA (by simpa using hB)).mp h
  choose c hc using hs
  obtain ⟨b, hb⟩ := Cardinal.infinite_pigeonhole c
    (by rw [← Order.cof_eq_cardinalMk]; exact Order.aleph0_le_cof)
    (by simpa only [Cardinal.ord_cardinalMk, Ordinal.cof_type] using hB)
  obtain ⟨q⟩ : Nonempty (A ≃ c ⁻¹' {b}) := Cardinal.eq.mp hb.symm
  refine ⟨fun a => Ioi (q a).1 ∩ g (q a).1 ⁻¹' {b}, ?_, ?_⟩
  · intro a
    simpa only [show c (q a).1 = b from (q a).2] using hc (q a).1
  · intro a a' haa'
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have heq : e z ⟨(q a).1, hz.1⟩ = e z ⟨(q a').1, hz'.1⟩ := by
      have h1 : e z ⟨(q a).1, hz.1⟩ = b := by
        simpa [g, show (q a).1 < z from hz.1] using hz.2
      have h2 : e z ⟨(q a').1, hz'.1⟩ = b := by
        simpa [g, show (q a').1 < z from hz'.1] using hz'.2
      exact h1.trans h2.symm
    have hval := congrArg (fun t : Iio z => t.1) ((e z).injective heq)
    exact haa' (q.injective (Subtype.ext hval))

/-- The initial ordinal of the successor of an infinite cardinal has a family of pairwise
disjoint stationary subsets indexed by the whole ordinal. -/
theorem exists_pairwise_disjoint_isStationary_succ {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) :
    ∃ s : (succ k).ord.ToType → Set (succ k).ord.ToType,
      (∀ a, IsStationary (s a)) ∧ Pairwise (Disjoint on s) := by
  let A := (succ k).ord.ToType
  have hA : Order.cof A = succ k := (Ordinal.cof_toType _).trans (isRegular_succ hk).cof_ord
  let : IsRegularCardinalOrder A := ⟨by rw [Ordinal.type_toType, hA]⟩
  let : NoMaxOrder A := Cardinal.noMaxOrder (hk.trans (le_succ k))
  let : Nonempty A := Cardinal.mk_ne_zero_iff.mp (by simp [A])
  let : Nonempty k.out := Cardinal.mk_ne_zero_iff.mp (by
    simpa using (aleph0_pos.trans_le hk).ne')
  have hle (a : A) : #(Iio a) ≤ #k.out := by
    rw [mk_out, ← lt_succ_iff]
    simpa only [A, Cardinal.mk_toType, Cardinal.card_ord] using
      (Cardinal.mk_Iio_lt a (by simp [A]))
  let e (a : A) : Iio a ↪ k.out := ((Cardinal.le_def _ _).mp (hle a)).some
  exact exists_pairwise_disjoint_isStationary_of_Iio_embedding
    (by rw [hA]; exact (hk.trans_lt (lt_succ k)).ne')
    (by rw [hA, mk_out]; exact lt_succ k) e
