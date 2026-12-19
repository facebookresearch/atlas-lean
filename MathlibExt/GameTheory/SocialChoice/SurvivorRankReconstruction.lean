/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Rank tomography from plurality after candidate withdrawals -/

@[expose] public section
namespace MathlibExt.GameTheory.SurvivorRankReconstruction

open Finset

/-- **Plurality sweep of one candidate.** For a finite electorate, let $B_i$ contain the
rivals that voter $i$ ranks below the designated candidate. Among survivor sets containing
that candidate and $k$ rivals, voter $i$ gives it the plurality vote exactly when all $k$
surviving rivals belong to $B_i$. The sweep sums the votes over those survivor sets, without
dividing by the number of sets. Preferences are strict; no randomness or tie rule between
plurality winners is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, describes plurality by
first choices. The complete withdrawal sweep is defined here. -/
def sweep {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C] (B : I → Finset C) (k : ℕ) :=
  ∑ T ∈ (univ : Finset C).powersetCard k, (univ.filter fun i => T ⊆ B i).card

private theorem count {C A : Type*} [Fintype A] [Fintype C] [DecidableEq C] (b : A → Finset C) (k) :
      sweep b k =
        ∑ j ∈ range (Fintype.card C + 1),
          ((univ.filter fun i => (b i).card=j).card * j.choose k) := by
    classical
    have row (i) : (∑ T ∈ (univ : Finset C).powersetCard k, if T ⊆ b i then 1 else 0) =
        (b i).card.choose k := by
      rw [← card_filter]; have sub : ((univ : Finset C).powersetCard k).filter (fun T => T ⊆ b i) =
          (b i).powersetCard k := by ext; simp [mem_powersetCard, and_comm]
      rw [sub, card_powersetCard]
    dsimp [sweep]; simp_rw [card_filter (fun i => _ ⊆ b i)]; rw [sum_comm]; simp_rw [row]
    have fiber := sum_fiberwise_of_maps_to
      (s := (univ : Finset A)) (t := range (Fintype.card C + 1))
      (g := fun i => (b i).card) (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)))
      (fun i => (b i).card.choose k)
    rw [← fiber]; apply sum_congr rfl; intro j _
    have one (i) (hi : i ∈ univ.filter (fun x => (b x).card=j)) :
        (b i).card.choose k=j.choose k := by
      rw [(mem_filter.mp hi).2]
    rw [sum_congr rfl one, sum_const, smul_eq_mul]

/-- **Rank counts from all withdrawal sizes.** With $m$ rivals, the vector of $m+1$
plurality sweep totals for a fixed candidate determines how many voters rank exactly $j$
rivals below it, for every $0≤j≤m$. In fact the total with $k$ surviving rivals is
$\sum_j h_j\binom jk$, where $h_j$ is that rank count. Two electorates have the same
sweep exactly when they have the same entire rank histogram. This says nothing about the
identity of the rivals below the candidate or their relative order. It includes the
one-candidate and empty-electorate cases.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, gives the plurality
rule. The binomial sweep and exact histogram identification are proved here. -/
theorem reconstruct {I J C : Type*} [Fintype I] [Fintype J] [Fintype C] [DecidableEq C]
    (B : I → Finset C) (E : J → Finset C) :
    let m := Fintype.card C; let h := fun j => (univ.filter fun i => (B i).card=j).card
    let h' := fun j => (univ.filter fun i => (E i).card=j).card
    (∀ k, sweep B k=∑ j ∈ range (m + 1), h j * j.choose k) ∧
      ((∀ k ≤ m, sweep B k=sweep E k) ↔ ∀ j ≤ m, h j=h' j) := by
  classical
  intro m h h'
  refine ⟨count B,⟨?_, ?_⟩⟩
  · intro eq j jm; have all (n k) (rel : n + k=m) : h k=h' k := by
      induction n using Nat.strong_induction_on generalizing k with
      | ind n ih =>
        have same := eq k (by omega); rw [count B, count E] at same
        change (∑ i ∈ range (m + 1), h i * i.choose k)=
          ∑ i ∈ range (m + 1), h' i * i.choose k at same
        let R := (range (m + 1)).erase k
        have rest (i) (ii : i ∈ R) : h i * i.choose k=h' i * i.choose k := by
          obtain ⟨ne, mem⟩ := mem_erase.mp ii; have im := mem_range.mp mem
          rcases lt_or_gt_of_ne ne with less|more
          · simp [Nat.choose_eq_zero_of_lt less]
          · rw [ih (m - i) (by omega) i (by omega)]
        have inside : k ∈ range (m + 1) := mem_range.mpr (by omega)
        have left := sum_erase_add (range (m + 1)) (fun i => h i * i.choose k) inside
        have right := sum_erase_add (range (m + 1)) (fun i => h' i * i.choose k) inside
        have terms := left.trans (same.trans right.symm)
        rw [sum_congr rfl rest] at terms
        exact Nat.add_left_cancel (by simpa only [Nat.choose_self, mul_one] using terms)
    exact all (m - j) j (by omega)
  · intro eq k _; rw [count B, count E]; apply sum_congr rfl; intro i hi
    change h i * i.choose k=h' i * i.choose k; rw [eq i (by simpa using mem_range.mp hi)]

end MathlibExt.GameTheory.SurvivorRankReconstruction
