/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Order.Minimal

/-!
# Hamidoune's sumset expansion bound

For a finite abelian group, adding a generating finset that contains zero increases the size
of any nonempty finset by at least half the size of the generating finset, unless the sumset
already fills the group. Iteration gives a lower bound on the size of repeated sumsets and a
sufficient condition for them to fill the group.

The proof uses Hamidoune's isoperimetric method. It is adapted from the finite-group argument in
the Lean formalization of Chan and He's *More on Change-Making and Related Problems*
(arXiv:2110.02503).
-/

open scoped Pointwise

namespace Finset

private def eligible {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S A : Finset G) : Prop := A.Nonempty ∧ A + S ≠ univ

private def boundary {G : Type*} [AddCommGroup G] [DecidableEq G] (S A : Finset G) : ℕ :=
  (A + S).card - A.card

private def fragment {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S A : Finset G) : Prop :=
  eligible S A ∧ ∀ B, eligible S B → boundary S A ≤ boundary S B

private def atom {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S A : Finset G) : Prop :=
  fragment S A ∧ ∀ B, fragment S B → A.card ≤ B.card

private lemma card_add_boundary {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S A : Finset G} (hS : S.Nonempty) :
    A.card + boundary S A = (A + S).card := by
  exact Nat.add_sub_of_le (card_le_card_add_right hS)

private lemma exists_atom {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : S ≠ univ) : ∃ A, atom S A := by
  have he : eligible S {0} := by simpa [eligible, singleton_zero] using hS
  obtain ⟨A, ha, hm⟩ := exists_minimalFor_of_wellFoundedLT (eligible S) (boundary S) ⟨_, he⟩
  have hf : fragment S A := ⟨ha, fun B hb => le_of_not_gt fun h =>
    (Nat.not_lt_of_ge (hm hb h.le)) h⟩
  obtain ⟨B, hb, hm⟩ := exists_minimalFor_of_wellFoundedLT (fragment S) card ⟨_, hf⟩
  exact ⟨B, hb, fun C hc => le_of_not_gt fun h => (Nat.not_lt_of_ge (hm hc h.le)) h⟩

private lemma translate_boundary {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S A : Finset G) (x : G) :
    boundary S (x +ᵥ A) = boundary S A := by
  simp [boundary, vadd_add_assoc]

private lemma translate_eligible {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S A : Finset G) (x : G) :
    eligible S (x +ᵥ A) ↔ eligible S A := by
  simp only [eligible, vadd_finset_nonempty, vadd_add_assoc, ne_eq]
  have he : x +ᵥ (A + S) = univ ↔ A + S = univ := by
    constructor
    · intro h
      have := congrArg (fun B : Finset G => -x +ᵥ B) h
      simpa using this
    · intro h
      simp [h]
  rw [he]

private lemma translate_fragment {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S A : Finset G} (h : fragment S A) (x : G) :
    fragment S (x +ᵥ A) := by
  refine ⟨(translate_eligible S A x).2 h.1, ?_⟩
  intro B hB
  rw [translate_boundary]
  exact h.2 B hB

private lemma translate_atom {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S A : Finset G} (h : atom S A) (x : G) :
    atom S (x +ᵥ A) := by
  exact ⟨translate_fragment h.1 x, by simpa using h.2⟩

private lemma exterior_fragment {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S A : Finset G} (hS : S.Nonempty) (h : fragment S A) :
    fragment S (-(A + S)ᶜ) := by
  let B := -(A + S)ᶜ
  have hB : B.Nonempty := by
    have : (A + S)ᶜ ≠ ∅ := by simpa using h.1.2
    exact (Finset.nonempty_iff_ne_empty.mpr this).neg
  have hs : B + S ⊆ -Aᶜ := by
    intro z hz
    obtain ⟨b, hb, s, hs, rfl⟩ := mem_add.mp hz
    simp only [B, mem_neg', mem_compl] at hb ⊢
    intro hh
    apply hb
    have : -(b + s) + s ∈ A + S := add_mem_add hh hs
    simpa using this
  have he : eligible S B := by
    refine ⟨hB, ?_⟩
    intro heq
    obtain ⟨a, ha⟩ := h.1.1
    have : -a ∈ -Aᶜ := hs (heq ▸ mem_univ _)
    have hh : a ∉ A := by simpa using this
    exact hh ha
  have hc : (B + S).card ≤ Fintype.card G - A.card := by
    simpa [card_compl] using card_le_card hs
  have hb : B.card + (A + S).card = Fintype.card G := by
    simp [B, card_compl_add_card]
  have hle : boundary S B ≤ boundary S A := by
    have h1 := card_add_boundary (A := A) hS
    have h2 := card_add_boundary (A := B) hS
    have h3 := A.card_le_univ
    omega
  refine ⟨he, fun C hC => ?_⟩
  exact hle.trans (h.2 C hC)

private lemma atom_small {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S A : Finset G} (hS : S.Nonempty) (h : atom S A) :
    2 * A.card + boundary S A ≤ Fintype.card G := by
  have hm := h.2 _ (exterior_fragment hS h.1)
  have he := card_compl_add_card (A + S)
  have hc := card_add_boundary (A := A) hS
  simp only [card_neg] at hm
  omega

private lemma boundary_lt_card {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S A : Finset G} (hS : S ≠ univ) (hs : S.Nonempty)
    (h : fragment S A) :
    boundary S A < S.card := by
  have hm := h.2 {0} (by simpa [eligible, singleton_zero] using hS)
  have hp := hs.card_pos
  have hh : boundary S {0} = S.card - 1 := by
    simp [boundary, card_singleton_add]
  rw [hh] at hm
  omega

private lemma atom_inter_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S A B : Finset G} (hS : S.Nonempty) (hs : S ≠ univ)
    (hA : atom S A) (hB : atom S B) (hi : (A ∩ B).Nonempty) : A = B := by
  have hab : A.card = B.card := le_antisymm (hA.2 _ hB.1) (hB.2 _ hA.1)
  have hk : boundary S A = boundary S B :=
    le_antisymm (hA.1.2 _ hB.1.1) (hB.1.2 _ hA.1.1)
  have hu : eligible S (A ∪ B) := by
    refine ⟨hi.mono inter_subset_union, ?_⟩
    intro hu
    have hc := card_union_add_card_inter (A + S) (B + S)
    have ha := card_add_boundary (A := A) hS
    have hb := card_add_boundary (A := B) hS
    have hm := atom_small hS hA
    have hsi : S.card ≤ ((A + S) ∩ (B + S)).card :=
      (card_le_card_add_left hi).trans (card_le_card inter_add_subset)
    have hlt := boundary_lt_card hs hS hA.1
    rw [union_add] at hu
    rw [hu, card_univ] at hc
    omega
  have hii : eligible S (A ∩ B) := by
    refine ⟨hi, fun hh => hA.1.1.2 ?_⟩
    apply eq_univ_of_forall
    intro x
    have : x ∈ (A ∩ B) + S := hh ▸ mem_univ _
    exact (add_subset_add_right inter_subset_left) this
  have hc := card_union_add_card_inter A B
  have hd := card_union_add_card_inter (A + S) (B + S)
  have he : ((A ∩ B) + S).card ≤ ((A + S) ∩ (B + S)).card :=
    card_le_card inter_add_subset
  have h1 := card_add_boundary (A := A) hS
  have h2 := card_add_boundary (A := B) hS
  have h3 := card_add_boundary (A := A ∩ B) hS
  have h4 := card_add_boundary (A := A ∪ B) hS
  rw [union_add] at h4
  have h5 := hA.1.2 _ hii
  have h6 := hA.1.2 _ hu
  have hfi : fragment S (A ∩ B) := by
    refine ⟨hii, fun C hC => ?_⟩
    have hh := hA.1.2 C hC
    omega
  have hia : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (hA.2 _ hfi)
  have hib : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (hB.2 _ hfi)
  exact hia.symm.trans hib

private lemma exists_atom_subgroup {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : S.Nonempty) (hs : S ≠ univ) :
    ∃ (H : AddSubgroup G) (B : Finset G),
      (∀ x, x ∈ B ↔ x ∈ H) ∧ atom S B := by
  obtain ⟨A, hA⟩ := exists_atom hs
  obtain ⟨a, ha⟩ := hA.1.1.1
  let B := -a +ᵥ A
  have hb : atom S B := translate_atom hA (-a)
  have h0 : (0 : G) ∈ B := by simpa [B, mem_neg_vadd_finset_iff]
  have ht (x : G) (hx : x ∈ B) : x +ᵥ B = B := by
    apply atom_inter_eq hS hs (translate_atom hb x) hb
    exact ⟨x, mem_inter.mpr ⟨by simpa using vadd_mem_vadd_finset (a := x) h0, hx⟩⟩
  let H : AddSubgroup G :=
    { carrier := B
      zero_mem' := h0
      add_mem' := by
        intro x y hx hy
        change x + y ∈ B
        rw [← ht x hx]
        exact vadd_mem_vadd_finset (a := x) hy
      neg_mem' := by
        intro x hx
        have : (0 : G) ∈ x +ᵥ B := (ht x hx).symm ▸ h0
        simpa [← neg_vadd_mem_iff] using this }
  exact ⟨H, B, fun _ => Iff.rfl, hb⟩

/-- Adding a zero-containing generating set `S` to a nonempty finset increases its cardinality
by at least half the size of `S` whenever the sumset is proper. -/
public theorem card_le_two_mul_card_add_sub_card {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S A : Finset G} (hzero : 0 ∈ S)
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) (hA : A.Nonempty)
    (hproper : A + S ≠ univ) : S.card ≤ 2 * ((A + S).card - A.card) := by
  have hS : S.Nonempty := ⟨0, hzero⟩
  have hs : S ≠ univ := by
    intro hs
    apply hproper
    rw [hs]
    obtain ⟨a, ha⟩ := hA
    apply eq_univ_of_forall
    intro x
    exact mem_add.mpr ⟨a, ha, x - a, mem_univ _, by simp⟩
  obtain ⟨H, B, hBH, hH⟩ := exists_atom_subgroup hS hs
  have hb0 : (0 : G) ∈ B := (hBH 0).mpr H.zero_mem
  have hn : ∃ s ∈ S, s ∉ H := by
    by_contra! hh
    have hle := (AddSubgroup.closure_le H).2 hh
    rw [hgen] at hle
    have he : H = ⊤ := top_unique hle
    apply hH.1.1.2
    have hB : B = univ := eq_univ_of_forall fun x => (hBH x).mpr (he ▸ AddSubgroup.mem_top x)
    rw [hB, univ_add_of_zero_mem hzero]
  obtain ⟨s, hsS, hsH⟩ := hn
  have hd : Disjoint B (s +ᵥ B) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hxy⟩ := mem_vadd_finset.mp hx'
    have hxx : x ∈ H := (hBH _).mp hx
    have hyy : y ∈ H := (hBH _).mp hy
    apply hsH
    have : x - y ∈ H := H.sub_mem hxx hyy
    simpa [← hxy] using this
  have hc1 : S.card ≤ (B + S).card :=
    card_le_card (by simpa using vadd_finset_subset_add (t := S) hb0)
  have hc2 : 2 * B.card ≤ (B + S).card := by
    have : B ∪ (s +ᵥ B) ⊆ B + S := by
      refine union_subset ?_ ?_
      · intro b hb
        simpa using add_mem_add hb hzero
      · simpa [add_comm] using (vadd_finset_subset_add (t := B) hsS)
    have := card_le_card this
    simpa [card_union_of_disjoint hd, Nat.two_mul] using this
  have he := card_add_boundary (A := B) hS
  have hmin := hH.1.2 A ⟨hA, hproper⟩
  unfold boundary at he hmin
  omega

/-- If the `n`-fold sumset of a zero-containing generating finset is proper, its cardinality
is at least `n` times half the cardinality of the generating finset. -/
public theorem mul_card_le_two_mul_card_nsmul {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hzero : 0 ∈ S)
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) {n : ℕ}
    (hn : n • S ≠ univ) : n * S.card ≤ 2 * (n • S).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul] at hn ⊢
    have hn' : n • S ≠ univ := by
      intro h
      exact hn (by rw [h, univ_add_of_zero_mem hzero])
    have hS : S.Nonempty := ⟨0, hzero⟩
    have hgrowth := card_le_two_mul_card_add_sub_card hzero hgen hS.nsmul hn
    have hcard := card_le_card_add_right (s := n • S) hS
    rw [Nat.succ_mul]
    have hi := ih hn'
    omega

/-- The `n`-fold sumset of a zero-containing generating finset fills the group when `n` times
the cardinality of the generating finset exceeds twice the group order. -/
public theorem nsmul_eq_univ_of_two_mul_card_lt {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hzero : 0 ∈ S)
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) {n : ℕ}
    (hn : 2 * Fintype.card G < n * S.card) : n • S = univ := by
  by_contra h
  have hcard := mul_card_le_two_mul_card_nsmul hzero hgen h
  have hle := (n • S).card_le_univ
  omega

end Finset
