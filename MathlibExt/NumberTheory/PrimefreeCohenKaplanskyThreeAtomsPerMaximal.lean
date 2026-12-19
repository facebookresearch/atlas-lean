/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.RingTheory.Ideal.Operations

/-! # Three distinct irreducibles in the maximal ideals of primefree Cohen–Kaplansky domains -/

namespace MetaMathlibExt

private lemma pickAtom {R : Type*} [CommRing R] {M : Ideal R} (hm : M.IsPrime)
    (P : Finset R) (hP : ∀ p ∈ P, Irreducible p)
    (hf : ∀ x : R, x ≠ 0 → ∃ L : List R, (∀ p ∈ L, p ∈ P) ∧ Associated L.prod x)
    {x : R} (hx : x ∈ M) (hx0 : x ≠ 0) : ∃ a ∈ M, Irreducible a ∧ a ∣ x := by
  obtain ⟨L,hL,ha⟩ := hf x hx0
  have mem : L.prod ∈ M := M.mem_of_dvd ha.dvd' hx
  have aux (l : List R) (hl : l.prod ∈ M) : ∃ a ∈ l, a ∈ M := by
    induction l with
    | nil => exact (hm.ne_top ((Ideal.eq_top_iff_one _).mpr hl)).elim
    | cons a t ih =>
      rcases hm.mem_or_mem hl with h | h
      · exact ⟨a,by simp,h⟩
      · obtain ⟨b,hb,hm'⟩ := ih h; exact ⟨b,by simp [hb],hm'⟩
  obtain ⟨a,h₁,h₂⟩ := aux L mem
  exact ⟨a,h₂,hP a (hL a h₁),(List.dvd_prod h₁).trans ha.dvd⟩

/-- **Every maximal ideal of a primefree Cohen–Kaplansky nonfield has at least three atoms.**
Suppose a nonfield domain has no prime elements, and its nonzero elements factor, up to units,
into products from a finite set of irreducibles. Each maximal ideal contains three irreducible
elements, no two of which differ by a unit factor.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 22, Example 22.6 (first assertion), p. 354. -/
public theorem primefree_cohen_kaplansky_three_atoms_per_maximal (R : Type*) [CommRing R]
    [IsDomain R] (hnf : ¬ IsField R) (hnp : ∀ a : R, ¬ Prime a) (P : Finset R)
    (hP : ∀ p ∈ P, Irreducible p)
    (hf : ∀ x : R, x ≠ 0 → ∃ L : List R, (∀ p ∈ L, p ∈ P) ∧ Associated L.prod x)
    (M : Ideal R) (hM : M.IsMaximal) :
    ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      ¬ Associated a b ∧ ¬ Associated a c ∧ ¬ Associated b c := by
  have hb : (⊥ : Ideal R) < M := bot_lt_iff_ne_bot.mpr fun he ↦
    hnf (Ring.isField_iff_maximal_bot.mpr (he ▸ hM))
  obtain ⟨x,hx,hx0⟩ := IsConcreteLE.exists_of_lt hb
  obtain ⟨a,ha,ia,_⟩ := pickAtom hM.isPrime P hP hf hx hx0
  have lt : Ideal.span {a} < M := lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem M).mpr ha)
    (fun he ↦ hnp a ((Ideal.span_singleton_prime ia.ne_zero).mp (he ▸ hM.isPrime)))
  obtain ⟨y,hy,hy0⟩ := IsConcreteLE.exists_of_lt lt
  obtain ⟨b,hb,ib,db⟩ :=
    pickAtom hM.isPrime P hP hf hy (fun he ↦ hy0 (he ▸ Submodule.zero_mem _))
  have nd : ¬ a ∣ b := fun h ↦ hy0 (Ideal.mem_span_singleton.mpr (h.trans db))
  have sumne : a+b≠0 := fun h ↦ nd ((dvd_add_right (dvd_refl a)).mp (h ▸ dvd_zero a))
  obtain ⟨c,hc,ic,dc⟩ := pickAtom hM.isPrime P hP hf (M.add_mem ha hb) sumne
  exact ⟨a,ha,b,hb,c,hc,ia,ib,ic,fun h ↦ nd h.dvd,
    fun h ↦ nd ((dvd_add_right (dvd_refl a)).mp (h.dvd.trans dc)),fun h ↦
      nd (ib.associated_of_dvd ia ((dvd_add_left (dvd_refl b)).mp (h.dvd.trans dc))).dvd'⟩

end MetaMathlibExt
