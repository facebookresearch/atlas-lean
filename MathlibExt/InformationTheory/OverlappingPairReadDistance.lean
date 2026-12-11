/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Errors in overlapping pair reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan measures ordinary coordinate
mismatches. The expanded overlapping-pair readout and run-boundary correction are local; received
reports here need not be consistent with one underlying word.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OverlappingPairReadDistance
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq A]

/-- **Pair reports.** Read the current symbol and the symbol at the next index. A cyclic
permutation gives the usual overlapping cyclic pairs. A received vector of reports need
not itself be the readout of a single word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan defines ordinary symbol
readout. This expanded coordinate observation map is local. -/
def readout (σ : I → I) (x : I → A) (i : I) := (x i,x (σ i))

/-- **Raw mismatch count.** Count unequal reports on a finite set of indices. The
alphabet can be either individual symbols or pairs; no normalization is applied.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Definition 5.2 uses relative
distance. Here the distance counts symbols or reports before division by block length. -/
def dist {B : Type*} [DecidableEq B] (x y : I → B) := #{i | x i ≠ y i}

private theorem balls {B : Type*} [DecidableEq B] (x y : I → B) (a b : ℕ) :
    (∃ z, dist x z ≤ a ∧ dist y z ≤ b) ↔ dist x y ≤ a+b := by
  classical
  let D := univ.filter (fun i ↦ x i ≠ y i)
  constructor
  · rintro ⟨z,h,k⟩
    have u : D ⊆ univ.filter (fun i ↦ x i ≠ z i) ∪ univ.filter (fun i ↦ y i ≠ z i) := by
      intro i; simp [D]; grind
    exact (card_le_card u).trans ((card_union_le ..).trans (Nat.add_le_add h k))
  · intro h; obtain ⟨T,sub,sz⟩ := D.exists_subset_card_eq (min_le_left D.card a)
    let z := fun i ↦ if i ∈ T then y i else x i
    have left : univ.filter (fun i ↦ x i ≠ z i)=T := by
      ext i; by_cases m : i ∈ T
      · simp [z,m,(mem_filter.mp (sub m)).2]
      · simp [z,m]
    have right : univ.filter (fun i ↦ y i ≠ z i)=D \ T := by
      ext i; by_cases m : i ∈ T <;> simp [D,z,m,ne_comm]
    change D.card ≤ a+b at h
    exact ⟨z,by unfold dist; rw [left,sz]; omega,
      by unfold dist; rw [right,card_sdiff_of_subset sub,sz]; omega⟩

/-- **Pair distance is ordinary distance plus entrances.** For finite words over any
alphabet with decidable equality and a successor map, each mismatch spoils its own report;
an additional report is spoiled exactly when a matched position points to a mismatch. On
a cycle this counts entrances to mismatch runs, with no entrance if all positions mismatch.
Two parents fit a common vector of possibly inconsistent reports under closed substitution
budgets iff their ordinary distance plus this boundary count fits the sum of budgets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book gives the usual Hamming
distance criterion for decoding. The exact boundary correction for the expanded pair readout is
derived here. -/
theorem entrances (σ : I → I) (x y : I → A) (a b : ℕ) :
    let M := #{i | x i = y i ∧ x (σ i) ≠ y (σ i)}
    dist (readout σ x) (readout σ y) = dist x y + M ∧
      ((∃ z : I → A × A, dist (readout σ x) z ≤ a ∧ dist (readout σ y) z ≤ b) ↔
        dist x y+M ≤ a+b) := by
  intro M
  have cnt : dist (readout σ x) (readout σ y) = dist x y+M := by
    dsimp [M,dist]; simp only [card_filter,← sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases e : x i=y i <;> by_cases n : x (σ i)=y (σ i) <;> simp [readout,e,n]
  exact ⟨cnt,(balls _ _ a b).trans (by rw [cnt])⟩

end MathlibExt.InformationTheory.OverlappingPairReadDistance
