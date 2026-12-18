/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Counting functions across the two width conventions for k-SAT

A clause that fails on an assignment fails throughout a subcube. If there are enough
variables, refine that subcube to codimension exactly `k` through the given assignment.
Conversely each such subcube is the failure set of a clause on `k` distinct variables.
Output negation thus transports counts of functions, not counts of formula presentations.

## References

* [J. Balogh et al., *Nearly all k-SAT functions are unate* (Theorem 1.1)][balogh2022unate].
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ExactWidthDuality

variable {n k : ℕ}

/-- A DNF on `n` bits whose terms test exactly `k` distinct coordinates. Each term stores
a coordinate set and a pattern; pattern bits off the set are ignored. An empty family
represents false, and a term on no coordinates represents true. -/
def HasExactDNF (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ T : Finset (Finset (Fin n) × (Fin n → Bool)),
    (∀ t ∈ T, t.1.card = k) ∧
      ∀ x, f x = true ↔ ∃ t ∈ T, ∀ i ∈ t.1, x i = t.2 i

private theorem of_cnf (hk : k ≤ n) {f : (Fin n → Bool) → Bool}
    (S : Finset (Finset (Fin n × Bool))) (width : ∀ C ∈ S, C.card ≤ k)
    (eval : ∀ x, f x = true ↔ ∀ C ∈ S, ∃ l ∈ C, x l.1 = l.2) :
    HasExactDNF k (fun x => !(f x)) := by
  classical
  let good (t : Finset (Fin n) × (Fin n → Bool)) :=
    t.1.card = k ∧ ∀ y, (∀ i ∈ t.1, y i = t.2 i) → f y = false
  refine ⟨Finset.univ.filter good, fun t ht => (Finset.mem_filter.mp ht).2.1, ?_⟩
  intro x
  simp only [Bool.not_eq_true']
  constructor
  · intro hx
    have bad : ¬ ∀ C ∈ S, ∃ l ∈ C, x l.1 = l.2 := by
      rw [← eval x, hx]
      decide
    push Not at bad
    obtain ⟨C, hC, miss⟩ := bad
    obtain ⟨I, hI, size⟩ := Finset.exists_superset_card_eq
      (show (C.image Prod.fst).card ≤ k from Finset.card_image_le.trans (width C hC))
      (by simpa using hk)
    refine ⟨(I, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, size, ?_⟩, fun _ _ => rfl⟩
    intro y hy
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨l, hl, hit⟩ := (eval y).mp h C hC
    exact miss l hl ((hy l.1 (hI (Finset.mem_image_of_mem _ hl))).symm.trans hit)
  · rintro ⟨t, ht, he⟩
    exact (Finset.mem_filter.mp ht).2.2 x he

private theorem of_dnf {f : (Fin n → Bool) → Bool}
    (h : HasExactDNF k (fun x => !(f x))) :
    ∃ S : Finset (Finset (Fin n × Bool)),
      (∀ C ∈ S, C.card ≤ k ∧ ∀ a ∈ C, ∀ b ∈ C, a.1 = b.1 → a = b) ∧
      ∀ x, f x = true ↔ ∀ C ∈ S, ∃ l ∈ C, x l.1 = l.2 := by
  classical
  obtain ⟨T, size, eval⟩ := h
  let clause (t : Finset (Fin n) × (Fin n → Bool)) := t.1.image fun i => (i, !(t.2 i))
  refine ⟨T.image clause, ?_, ?_⟩
  · intro C hC
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨Finset.card_image_le.trans (size t ht).le, ?_⟩
    intro a ha b hb e
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    change i = j at e
    rw [e]
  · intro x
    constructor
    · intro hx C hC
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hC
      have bad : ¬ ∀ i ∈ t.1, x i = t.2 i := by
        intro he
        have e := (eval x).mpr ⟨t, ht, he⟩
        simp [hx] at e
      push Not at bad
      obtain ⟨i, hi, ne⟩ := bad
      exact ⟨(i, !(t.2 i)), Finset.mem_image.mpr ⟨i, hi, rfl⟩, Bool.eq_not_iff.mpr ne⟩
    · intro hs
      by_contra hn
      obtain ⟨t, ht, he⟩ := (eval x).mp (by simpa using hn)
      obtain ⟨l, hl, hit⟩ := hs (clause t) (Finset.mem_image_of_mem _ ht)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
      exact (Bool.eq_not_iff.mp hit) (he i hi)

/-- For `k ≤ n`, complementing the output takes functions given by CNFs of width at most
`k` with distinct variables per clause to exactly the functions given by DNFs of width
exactly `k`. The equivalence of the conventions is proved here, not the density limit.

Source: [J. Balogh et al., *Nearly all k-SAT functions are unate*
(Theorem 1.1)][balogh2022unate]. -/
theorem cnf_iff_exact_dnf (hk : k ≤ n) (f : (Fin n → Bool) → Bool) :
    (∃ S : Finset (Finset (Fin n × Bool)),
      (∀ C ∈ S, C.card ≤ k ∧ ∀ a ∈ C, ∀ b ∈ C, a.1 = b.1 → a = b) ∧
      ∀ x, f x = true ↔ ∀ C ∈ S, ∃ l ∈ C, x l.1 = l.2) ↔
      HasExactDNF k (fun x => !(f x)) := by
  refine ⟨?_, of_dnf⟩
  rintro ⟨S, hS, eval⟩
  exact of_cnf hk S (fun C hC => (hS C hC).1) eval

/-- For `k ≤ n`, the two conventions give equal numbers of distinct functions satisfying
any output-negation invariant predicate `P`. Take `P` constantly true for total counts.
This finite counting bridge is derived here.

Source: [J. Balogh et al., *Nearly all k-SAT functions are unate*
(Theorem 1.1)][balogh2022unate]. -/
theorem count_eq (hk : k ≤ n) (P : ((Fin n → Bool) → Bool) → Prop)
    (neg : ∀ f, P f ↔ P (fun x => !(f x))) :
    Nat.card {f : (Fin n → Bool) → Bool //
      (∃ S : Finset (Finset (Fin n × Bool)),
        (∀ C ∈ S, C.card ≤ k ∧ ∀ a ∈ C, ∀ b ∈ C, a.1 = b.1 → a = b) ∧
        ∀ x, f x = true ↔ ∀ C ∈ S, ∃ l ∈ C, x l.1 = l.2) ∧ P f} =
      Nat.card {f : (Fin n → Bool) → Bool // HasExactDNF k f ∧ P f} := by
  let e := Function.Involutive.toPerm (fun (f : (Fin n → Bool) → Bool) x => !(f x))
    (by intro f; funext x; exact Bool.not_not _)
  exact Nat.card_congr (Equiv.subtypeEquiv e fun f =>
    and_congr (cnf_iff_exact_dnf hk f) (neg f))

/-- If each coordinate has some fixed direction in which truth is preserved, the same
holds after complementing the output, and conversely. The edge relation `E` may in
particular consist of all false-to-true changes in coordinate `i` alone. -/
theorem polarity_iff {α ι : Type*} (E : ι → α → α → Prop) (f : α → Bool) :
    (∀ i, (∀ x y, E i x y → f x = true → f y = true) ∨
      (∀ x y, E i x y → f y = true → f x = true)) ↔
    (∀ i, (∀ x y, E i x y → (!f x) = true → (!f y) = true) ∨
      (∀ x y, E i x y → (!f y) = true → (!f x) = true)) := by
  have flip (a b : Bool) : ((!a) = true → (!b) = true) ↔ (b = true → a = true) := by
    cases a <;> cases b <;> decide
  simp only [flip, or_comm]

end MathlibExt.Combinatorics.ExactWidthDuality
