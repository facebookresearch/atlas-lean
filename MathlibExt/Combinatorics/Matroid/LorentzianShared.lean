/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
public import Mathlib.Combinatorics.Matroid.Minor.Contract

/-!
# Lemmas shared by the Lorentzian matroid polynomials

These lemmas serve both `MathlibExt.Combinatorics.Matroid.IndependenceLorentzian` and
`MathlibExt.Combinatorics.Matroid.BasisLorentzian`: the selections of at most one element from
each fibre of a map, with the expansion of a product of fibre sums over them; the description of
the independent sets of at most two elements of a matroid by parallel classes; and the membership
of the zero polynomial in every `L m d`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted

open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

section Partition

variable {α β R : Type*} [CommSemiring R]

/-- **Selections from the fibres of a map.** The subsets of `U` on which `c` is injective, that is,
the subsets of `U` with at most one element in each fibre of `c`. -/
noncomputable def selections (U : Finset α) (c : α → β) : Finset (Finset α) :=
  open Classical in U.powerset.filter fun A => Set.InjOn c A

/-- A finset lies in `selections U c` exactly when it is contained in `U` and `c` is injective on
it. -/
lemma mem_selections {U A : Finset α} {c : α → β} :
    A ∈ selections U c ↔ A ⊆ U ∧ Set.InjOn c A := by
  classical simp [selections]

open scoped Classical in
/-- **Products of fibre sums.** For a finset `s` of classes, the product over `j ∈ s` of the sum of
`w` over the elements of `U` in the class `j` is the sum, over the selections from `U` whose set of
classes is exactly `s`, of the product of `w`: choosing one element in each fibre is equivalent to
choosing a subset on which `c` is injective and has image `s`. -/
lemma prod_fiber_sums (U : Finset α) (c : α → β) (s : Finset β) (w : α → R) :
    ∏ j ∈ s, (∑ i ∈ U.filter (fun i => c i = j), w i) =
      ∑ A ∈ (selections U c).filter (fun A => A.image c = s), ∏ i ∈ A, w i := by
  classical
  rw [Finset.prod_sum]
  let range (p : ∀ j ∈ s, α) := s.attach.image (fun j => p j.1 j.2)
  have entry {p : ∀ j ∈ s, α} (hp : p ∈ s.pi fun j => U.filter (fun i => c i = j))
      (j : β) (hj : j ∈ s) : p j hj ∈ U ∧ c (p j hj) = j :=
    Finset.mem_filter.mp (Finset.mem_pi.mp hp _ hj)
  have hr {p : ∀ j ∈ s, α} {i : α} : i ∈ range p ↔ ∃ j, ∃ h : j ∈ s, p j h = i := by
    simp [range]
  have h_image {p : ∀ j ∈ s, α} (hp : p ∈ s.pi fun j => U.filter (fun i => c i = j)) :
      (range p).image c = s := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨j, hs, rfl⟩ := hr.mp hi
      rw [(entry hp j hs).2]
      exact hs
    · intro hj
      exact Finset.mem_image.mpr ⟨_, hr.mpr ⟨j, hj, rfl⟩, (entry hp j hj).2⟩
  refine Finset.sum_bij (fun p _ => range p) ?_ ?_ ?_ ?_
  · intro p hp
    refine Finset.mem_filter.mpr ⟨mem_selections.mpr ⟨?_, ?_⟩, h_image hp⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := hr.mp hi
      exact (entry hp j hj).1
    · intro i hi l hl he
      obtain ⟨j, hj, rfl⟩ := hr.mp hi
      obtain ⟨j', hj', rfl⟩ := hr.mp hl
      have h := (entry hp j hj).2.symm.trans (he.trans (entry hp j' hj').2)
      subst j'
      rfl
  · intro p hp q hq he
    funext j hj
    have h : p j hj ∈ range q := he ▸ hr.mpr ⟨j, hj, rfl⟩
    obtain ⟨j', hj', hh⟩ := hr.mp h
    have : j' = j := (entry hq j' hj').2.symm.trans ((congrArg c hh).trans (entry hp j hj).2)
    subst j'
    exact hh.symm
  · intro A hA
    obtain ⟨hA, him⟩ := Finset.mem_filter.mp hA
    obtain ⟨hU, hI⟩ := mem_selections.mp hA
    have exists_i (j) (hj : j ∈ s) : ∃ i ∈ A, c i = j := by
      rw [← him] at hj
      exact Finset.mem_image.mp hj
    choose p hmem hval using exists_i
    refine ⟨p, Finset.mem_pi.mpr (fun j hj => Finset.mem_filter.mpr
      ⟨hU (hmem j hj), hval j hj⟩), ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := hr.mp hi
      exact hmem j hj
    · intro hi
      have hj := him ▸ Finset.mem_image_of_mem c hi
      exact hr.mpr ⟨c i, hj, hI (hmem _ hj) hi (hval _ hj)⟩
  · intro p hp
    symm
    apply Finset.prod_image
    intro j _ j' _ he
    exact Subtype.ext ((entry hp j j.2).2.symm.trans ((congrArg c he).trans (entry hp j' j'.2).2))

end Partition

variable {n : ℕ}

/-- **Independent sets of size at most two.** A finset of at most two elements is independent in
a matroid exactly when its elements are nonloops lying in distinct parallel classes, the class of a
nonloop being identified by the closure of its singleton, as in the proof of Lemma 4.2 of Anari,
Liu, Oveis Gharan and Vinzant, *Log-concave polynomials III*. -/
lemma small_indep (M : _root_.Matroid (Fin n)) (A : Finset (Fin n)) (hd : A.card ≤ 2) :
    M.Indep (A : Set (Fin n)) ↔
      (∀ i ∈ A, M.IsNonloop i) ∧ Set.InjOn (fun i => M.closure {i}) A := by
  classical
  constructor
  · intro h
    refine ⟨fun i hi => h.isNonloop_of_mem hi, ?_⟩
    intro i hi j hj he
    exact ((h.isNonloop_of_mem hi).closure_eq_closure_iff_eq_or_dep
      (h.isNonloop_of_mem hj)).mp he |>.resolve_right
        (fun hn => hn (h.subset (Set.insert_subset hi (Set.singleton_subset_iff.mpr hj))))
  · rintro ⟨h, hinj⟩
    have hc : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
    rcases hc with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      simp
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      simpa using (h i (by simp)).indep
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      have hi := h i (by simp)
      have hj := h j (by simp)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.injOn_pair] at hinj ⊢
      by_contra hn
      exact hij (hinj ((hi.closure_eq_closure_iff_eq_or_dep hj).mpr (Or.inr hn)))

/-- The zero polynomial lies in `L m d` in every degree `d`. -/
lemma zero_mem_L (m : ℕ) : ∀ d (g : H m d), g.1 = 0 → g ∈ L m d
  | 0, g, hg | 1, g, hg | 2, g, hg => ⟨Or.inl hg, by simp [hg]⟩
  | d + 3, g, hg => by
    refine ⟨⟨?_, by simp [hg]⟩, fun i => zero_mem_L m (d + 2) _ ?_⟩
    · intro α hα
      simp [hg] at hα
    · simp [hg]

end MathlibExt.Combinatorics.LorentzianToolboxWanted
