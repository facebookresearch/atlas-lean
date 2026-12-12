/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Maximum sets avoiding neighbors in an even-length path -/

@[expose] public section
namespace PairExtremizers

/-- **Select one endpoint per pair, changing side at a cut.**
Positions are numbered from zero, so pair $i$ consists of $2i$ and $2i+1$. For each of the
$n$ pairs select its lower member before the cut and its upper member from the cut onward.
Add one to the selected labels to recover the exercise's interval starting at one.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 1, Exercise 1.7, p. 19,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This parametrization
supplies the equality cases for the exercise. -/
def pattern (n c : Nat) := (Finset.range n).image fun i => if i<c then 2*i else 2*i+1

private theorem mem_pattern (n c x : Nat) : x ∈ pattern n c ↔
    x/2 < n ∧ (if x/2 < c then x%2=0 else x%2=1) := by
  simp only [pattern,Finset.mem_image,Finset.mem_range]; constructor
  · rintro ⟨j,hj,e⟩; split at e <;> split_ifs <;> omega
  · rintro ⟨h,e⟩; refine ⟨x/2,h,?_⟩; split_ifs at * <;> omega

/-- **Every cut gives a maximum-size candidate without neighbors.**
For a cut between zero and $n$, its pattern on the first $2n$ positions contains exactly
$n$ entries, all inside the interval, with no two consecutive. Different allowed cuts
give different subsets, including the two endpoint cuts.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 1, Exercise 1.7, p. 19,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This verifies the
sharp constructions, including the empty interval. -/
theorem sharp (n c : Nat) (hc : c ≤ n) : (pattern n c).card = n ∧
    (∀ x ∈ pattern n c, x < 2*n ∧ x+1 ∉ pattern n c) ∧
    ∀ d ≤ n, pattern n c = pattern n d → c=d := by
  have inj : Function.Injective (fun i : Nat => if i<c then 2*i else 2*i+1) := by
    intro i j e; dsimp only at e; split_ifs at e <;> omega
  refine ⟨by simp [pattern,Finset.card_image_of_injective _ inj],?_,?_⟩
  · intro x hx; rw [mem_pattern] at hx; refine ⟨by omega,?_⟩
    intro ht; rw [mem_pattern] at ht; split_ifs at hx ht <;> omega
  · intro d hd same
    have obs (j : Nat) (h : j<n) : (j<c ↔ j<d) := by
      have e := Finset.ext_iff.mp same (2*j)
      simpa [mem_pattern,h] using e
    rcases lt_trichotomy c d with h|h|h
    · have := (obs c (by omega)).2 h; omega
    · exact h
    · have := (obs d (by omega)).1 h; omega

/-- **Pigeonhole bound with all equality cases.**
For a subset $S$ of the first $2n$ positions having no consecutive entries, the size is
at most $n$. Equality holds precisely for the cut patterns. The upper choice in one pair
forces the upper choice in the next pair whenever every pair is represented.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 1, Exercise 1.7, p. 19,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
a consecutive pair above the bound. The cut characterization at the bound is proved here. -/
theorem classify (n : Nat) (S : Finset Nat) (inside : ∀ x ∈ S, x < 2 * n)
    (sep : ∀ x ∈ S, x + 1 ∉ S) : S.card ≤ n ∧ (S.card=n ↔ ∃ c ≤ n, S = pattern n c) := by
  have inj : Set.InjOn (fun x : Nat => x/2) (S : Set Nat) := by
    intro x hx y hy e; change x/2 = y/2 at e
    by_contra ne; rcases (show y=x+1 ∨ x=y+1 by omega) with h|h
    · exact sep x hx (h ▸ hy)
    · exact sep y hy (h ▸ hx)
  have sub : S.image (·/2) ⊆ Finset.range n := by
    simpa only [Finset.image_subset_iff,Finset.mem_range] using (show ∀ x ∈ S, x/2<n by
      intro x hx; have := inside x hx; omega)
  have card := Finset.card_image_of_injOn inj
  have le := Finset.card_le_card sub
  refine ⟨by simpa [card] using le,⟨?_,?_⟩⟩
  · intro full
    have filled := Finset.eq_of_subset_of_card_le sub (by simp [card,full])
    have choice (i) (hi : i<n) : 2*i ∈ S ∨ 2*i+1 ∈ S := by
      have mem : i ∈ S.image (·/2) := filled ▸ Finset.mem_range.mpr hi
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp mem
      rcases (show x=2*i ∨ x=2*i+1 by omega) with h|h
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
    have propagate {i j} (le : i ≤ j) (hj : j<n) (h : 2*i+1 ∈ S) : 2*j+1 ∈ S := by
      induction j,le using Nat.le_induction with
      | base => exact h
      | succ k hk ih =>
        rcases choice (k+1) hj with bad|ok
        · have e := sep _ (ih (by omega)); exact (e (by convert bad using 1)).elim
        · exact ok
    let c := Nat.find (show ∃ i, i=n ∨ 2*i+1 ∈ S from ⟨n,.inl rfl⟩)
    have hc : c ≤ n := Nat.find_min' _ (.inl rfl)
    have lower (i : Nat) (hi : i<n) : 2*i ∈ S ↔ i<c := by
      constructor
      · intro h; by_contra! big
        rcases Nat.find_spec (show ∃ i, i=n ∨ 2*i+1 ∈ S from ⟨n,.inl rfl⟩) with eq|up
        · change c=n at eq; omega
        · exact sep _ h (propagate big hi up)
      · intro lt; exact (choice i hi).resolve_right (fun up => Nat.find_min _ lt (.inr up))
    refine ⟨c,hc,?_⟩; ext x; rw [mem_pattern]
    have alt : x=2*(x/2) ∨ x=2*(x/2)+1 := by omega
    by_cases hi : x/2<n
    · have lo := lower (x/2) hi; have either := choice (x/2) hi
      have ex := sep (2*(x/2)); split_ifs <;> grind
    · exact iff_of_false (fun hx => by have := inside _ hx; omega) (by simp [hi])
  · rintro ⟨c,hc,rfl⟩; exact (sharp n c hc).1

end PairExtremizers
