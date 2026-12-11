/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Order.WellFoundedSet

/-!
# Regularity of scattered subsequence closures

Higman's well-quasi-order on words makes the minimal members of an upward-closed language
a finite antichain. Each minimal member specifies a regular language: one must encounter its
letters in order, but may skip intervening letters. Complementation turns this description into
a finite forbidden-pattern test for a downward-closed language.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Theorem 2.10.1, p. 77; §2.10.2, pp. 78–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The theorem states
regularity of the deletion closure of any language on a finite alphabet. The text gives its proof
for the binary alphabet. Here the proof uses the word well-quasi-order for the full
finite-alphabet statement.
-/

public section

namespace Language

variable {α : Type*}

private theorem sublist_wqo [Finite α] : WellQuasiOrdered (@List.Sublist α) := by
  have h := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (@Eq α)
    (Set.finite_univ.partiallyWellOrderedOn (s := (Set.univ : Set α)))
  intro f
  obtain ⟨i, j, hij, hp⟩ := h.exists_lt (f := f) (by simp)
  refine ⟨i, j, hij, ?_⟩
  simpa only [List.sublistForall₂_iff, List.forall₂_eq_eq_eq, exists_eq_left'] using hp

/-- **Finite basis of scattered patterns.**
Let $L$ be any set of finite words over a finite alphabet. Some finite subset $B$ of $L$
has the following property: every word of $L$ contains a member of $B$ as a subsequence
in the original order, not necessarily in consecutive positions. No decision procedure
for $L$ is required.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Theorem 2.10.1, p. 77; §2.10.2, pp. 78–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The theorem states
regularity of the deletion closure of any language on a finite alphabet. The text gives its proof
for the binary alphabet. The finite basis for an arbitrary language, under scattered subsequence,
is proved here using the word well-quasi-order. -/
theorem exists_finset_sublist_basis [Finite α] (L : Language α) :
    ∃ B : Finset (List α), (∀ u ∈ B, u ∈ L) ∧ ∀ v ∈ L, ∃ u ∈ B, u.Sublist v := by
  classical
  let M : Set (List α) := {u | u ∈ L ∧ ∀ v ∈ L, v.Sublist u → v = u}
  have hanti : IsAntichain List.Sublist M := by
    intro u hu v hv hne hsub
    exact hne (hv.2 u hu.1 hsub)
  have hfin := hanti.finite_of_wellQuasiOrdered sublist_wqo
  refine ⟨hfin.toFinset, fun u hu ↦ ((hfin.mem_toFinset.mp hu : u ∈ M).1), ?_⟩
  intro v
  induction v using (measure (List.length (α := α))).wf.induction with
  | h v ih =>
    intro hv
    by_cases hm : ∀ u ∈ L, u.Sublist v → u = v
    · exact ⟨v, hfin.mem_toFinset.mpr ⟨hv, hm⟩, .refl _⟩
    · push Not at hm
      obtain ⟨u, hu, huv, hne⟩ := hm
      have hlt : u.length < v.length := lt_of_not_ge (fun hle ↦ hne (huv.eq_of_length_le hle))
      obtain ⟨b, hb, hbu⟩ := ih u hlt hu
      exact ⟨b, hb, hbu.trans huv⟩

private def cone (u : List α) : Language α := {v | u.Sublist v}

private def containing (a : α) : Language α := {v | a ∈ v}

private theorem regular_contains (a : α) : (containing a).IsRegular := by
  have he : containing a = (⊤ * {[a]} * ⊤ : Language α) := by
    ext v
    change a ∈ v ↔ v ∈ (⊤ * {[a]} * ⊤ : Language α)
    simp only [mem_mul, mem_singleton]
    constructor
    · intro ha
      obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
      exact ⟨l ++ [a], ⟨l, trivial, [a], rfl, rfl⟩, r, trivial, by simp⟩
    · rintro ⟨_, ⟨l, _, _, rfl, rfl⟩, r, _, rfl⟩
      simp
  rw [he]
  exact Cslib.Language.IsRegular.mul
    (Cslib.Language.IsRegular.mul Cslib.Language.IsRegular.top (Cslib.Language.IsRegular.char a))
    Cslib.Language.IsRegular.top

private theorem regular_cone (u : List α) : (cone u).IsRegular := by
  induction u with
  | nil =>
    have he : cone ([] : List α) = ⊤ := by ext v; exact iff_of_true v.nil_sublist trivial
    rw [he]
    exact Cslib.Language.IsRegular.top
  | cons a u ih =>
    have he : cone (a :: u) = containing a * cone u := by
      ext v
      change (a :: u).Sublist v ↔ _
      rw [List.cons_sublist_iff, mem_mul]
      constructor
      · rintro ⟨l, r, rfl, ha, hr⟩
        exact ⟨l, ha, r, hr, rfl⟩
      · rintro ⟨l, ha, r, hr, rfl⟩
        exact ⟨l, r, rfl, ha, hr⟩
    rw [he]
    exact Cslib.Language.IsRegular.mul (regular_contains a) ih

/-- **Upward-closed subsequence languages are regular.**
Let $L$ be a language over a finite alphabet. Suppose inserting any finite number of letters,
in any positions, into a word of $L$ still yields a word of $L$. Then a finite-state automaton
recognizes $L$, without any prior effectiveness assumption on membership.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Theorem 2.10.1, p. 77; §2.10.2, pp. 78–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The theorem states
regularity of the deletion closure of any language on a finite alphabet. The text gives its proof
for the binary alphabet. Regularity of the upward-closed language is the counterpart proved here. -/
theorem isRegular_of_sublist_upward [Finite α] (L : Language α)
    (hL : ∀ u ∈ L, ∀ v, u.Sublist v → v ∈ L) : L.IsRegular := by
  obtain ⟨B, hBL, hcover⟩ := exists_finset_sublist_basis L
  have he : L = ⨆ p : B, cone p.val := by
    ext v
    rw [mem_iSup]
    constructor
    · intro hv
      obtain ⟨p, hp, hs⟩ := hcover v hv
      exact ⟨⟨p, hp⟩, hs⟩
    · rintro ⟨p, hp⟩
      exact hL p.val (hBL p.val p.property) v hp
  rw [he]
  simpa only [Set.mem_univ, iSup_pos] using Cslib.Language.IsRegular.iSup
    (s := (Set.univ : Set B)) (l := fun p ↦ cone p.val) (fun p _ ↦ regular_cone p.val)

/-- **Regularity after arbitrary insertions.**
Given any language $L$ of finite words over a finite alphabet, the words containing some member
of $L$ as an order-preserving subsequence form a regular language. The matched positions may be
separated by other letters, and $L$ itself need not be regular or decidable.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Theorem 2.10.1, p. 77; §2.10.2, pp. 78–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The theorem states
regularity of the deletion closure of any language on a finite alphabet. The text gives its proof
for the binary alphabet. The insertion-closure result is derived here. -/
theorem isRegular_supersequences [Finite α] (L : Language α) :
    IsRegular {v | ∃ u ∈ L, List.Sublist u v} := by
  apply isRegular_of_sublist_upward
  rintro _ ⟨p, hp, hpu⟩ v huv
  exact ⟨p, hp, hpu.trans huv⟩

/-- **Higman's subsequence-closure theorem.**
For every finite alphabet and every language $L$ over it, take all words obtainable from a
member of $L$ by dropping letters while keeping the retained letters in their original order.
This language is regular. Deleting nothing is allowed; there is no assumption that $L$ is
regular, enumerable or decidable.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Theorem 2.10.1, p. 77; §2.10.2, pp. 78–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The theorem states
regularity of the deletion closure of any language on a finite alphabet. The text gives its proof
for the binary alphabet. The proof here works for every finite alphabet. -/
theorem isRegular_subsequences [Finite α] (L : Language α) :
    IsRegular {u | ∃ v ∈ L, List.Sublist u v} := by
  apply IsRegular.of_compl
  apply isRegular_of_sublist_upward
  rintro u hu v huv ⟨w, hw, hvw⟩
  exact hu ⟨w, hw, huv.trans hvw⟩

/-- **Finite forbidden patterns for a deletion closure.**
Let $L$ be any language on a finite alphabet. There is a finite family $B$ of words such
that a word occurs as a scattered subsequence of a member of $L$ exactly when it contains
no member of $B$ as a scattered subsequence. In both occurrences, letters are matched in order
and need not be consecutive. This asserts existence, not an algorithm taking $L$ as input.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Theorem 2.10.1, p. 77; §2.10.2, pp. 78–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The theorem states
regularity of the deletion closure of any language on a finite alphabet. The text gives its proof
for the binary alphabet. The global finite forbidden-pattern description is derived here; the book
uses bounded binary run classes in its proof. -/
theorem exists_finset_forbidden_subsequences [Finite α] (L : Language α) :
    ∃ B : Finset (List α), ∀ u, (∃ v ∈ L, List.Sublist u v) ↔ ∀ b ∈ B, ¬ List.Sublist b u := by
  let D : Language α := {u | ∃ v ∈ L, List.Sublist u v}
  obtain ⟨B, hB, hcover⟩ := exists_finset_sublist_basis Dᶜ
  refine ⟨B, fun u ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv, huv⟩ b hb hbu
    exact hB b hb ⟨v, hv, hbu.trans huv⟩
  · intro h
    by_contra hnot
    obtain ⟨b, hb, hbu⟩ := hcover u hnot
    exact h b hb hbu

end Language
