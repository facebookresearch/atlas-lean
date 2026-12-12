/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Recovering original plurality counts after labeled withdrawals -/

@[expose] public section
namespace MathlibExt.GameTheory.WithdrawalTableFiber
open Finset

/-- **Explanation of a withdrawal tally by first and second choices.** Write $t_j$ for
candidate $j$'s original plurality count. The entry $Q_{ij}$ counts ballots ranking $i$
first and $j$ second; its diagonal is zero and its row sums are $t_i$. After withdrawing
$i$, every survivor $j$ gets $t_j+Q_{ij}$ votes. Only these first two ranks are modeled;
ballots are anonymous and completions below second place are not identified.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, describes plurality.
The labeled single-withdrawal observations are defined here. -/
def Explains {C : Type*} [Fintype C] (n : ℕ) (R : C → C → ℕ) (t : C → ℕ) (Q : C → C → ℕ) :=
  (∑ j, t j)=n ∧ (∀ i, Q i i=0 ∧ (∑ j, Q i j)=t i) ∧ ∀ i j, i ≠ j → R i j=t j + Q i j

private theorem fill {C : Type*} (u : C → ℕ) (S : Finset C) :
    ∀ n ≤ ∑ j ∈ S, u j, ∃ t : C → ℕ, (∀ j, t j ≤ u j) ∧ (∑ j ∈ S, t j)=n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro n h; simp only [sum_empty, Nat.le_zero] at h; exact ⟨fun _ => 0, by simp, by simp [h]⟩
  | @insert i S hi ih =>
    intro n h; rw [sum_insert hi] at h; let a := min n (u i)
    obtain ⟨v, ok, total⟩ := ih (n - a) (by dsimp [a]; omega)
    let w := Function.update v i a
    refine ⟨w, ?_, ?_⟩
    · intro j; by_cases e : j=i
      · subst j; simp [w, a]
      · simpa [w, e] using ok j
    · rw [sum_insert hi]; have rest : (∑ j ∈ S, w j)=∑ j ∈ S, v j := by
        exact sum_congr rfl (fun j mem => Function.update_of_ne (by rintro rfl; contradiction) ..)
      rw [rest, total]; simp [w, a]

/-- **Feasibility and the complete inverse of a one-withdrawal table.** Assume at least
two candidates and an observed row of $n$ votes among the survivors for every deleted
candidate. Let $u_j$ be the smallest reading for $j$ in a row that retains it. Then all
possible original count vectors are exactly the integer vectors with total $n$ and
each entry at most $u_j$. For every such vector the first-two-rank table is unique:
off the diagonal its entries are the observed tallies less the original counts (the
subtraction is nonnegative); the diagonal is zero. Some profile exists exactly when the
sum of the column caps is at least $n$. The diagonal of the observed table is ignored.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, uses first choices.
The labeled inverse and feasibility criterion are proved here. -/
theorem recover {C : Type*} [Fintype C] [Nontrivial C] [DecidableEq C] (n : ℕ) (R : C → C → ℕ)
    (rows : ∀ i, (∑ j ∈ univ.erase i, R i j) = n) :
    let U := fun j => (univ.erase j).inf' (by obtain ⟨i, h⟩ := exists_ne j; exact ⟨i, by simpa⟩)
        (fun i => R i j)
    (∀ t : C → ℕ, (∃ Q, Explains n R t Q) ↔ (∑ j, t j)=n ∧ ∀ j, t j ≤ U j) ∧
      ((∃ t Q, Explains n R t Q) ↔ n ≤ ∑ j, U j) ∧
      ∀ t Q, Explains n R t Q → ∀ i j, Q i j=if i=j then 0 else R i j - t j := by
  classical
  intro U
  have cap t j : t ≤ U j ↔ ∀ i, i ≠ j → t ≤ R i j := by dsimp [U]; rw [le_inf'_iff]; simp
  have law t : (∃ Q, Explains n R t Q) ↔ (∑ j, t j)=n ∧ ∀ j, t j ≤ U j := by
    constructor
    · rintro ⟨Q, tot, _, eq⟩; refine ⟨tot, fun j => (cap _ _).2 ?_⟩
      intro i ne; rw [eq i j ne]; omega
    · rintro ⟨tot, bound⟩; let Q := fun i j => if i=j then 0 else R i j - t j
      have add i j (ne : i ≠ j) : t j + Q i j=R i j := by
        have le := (cap _ j).1 (bound j) i ne; simp [Q, ne]; omega
      refine ⟨Q, tot, ?_, fun i j ne => (add i j ne).symm⟩; intro i
      have diag : Q i i=0 := by simp [Q]
      have eq : (∑ j ∈ univ.erase i, (t j + Q i j))=n := by
        rw [← rows i]; exact sum_congr rfl (fun j h => add i j (ne_of_mem_erase h).symm)
      rw [sum_add_distrib] at eq
      have a := sum_erase_add univ t (mem_univ i); have b := sum_erase_add univ (Q i) (mem_univ i)
      rw [tot] at a; rw [diag, add_zero] at b; exact ⟨diag, by omega⟩
  refine ⟨law,⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, Q, ok⟩; obtain ⟨tot, bd⟩ := (law t).1 ⟨Q, ok⟩
    rw [← tot]; exact sum_le_sum (fun i _ => bd i)
  · intro h; obtain ⟨t, bd, tot⟩ := fill U univ n h; exact ⟨t, (law t).2 ⟨tot, bd⟩⟩
  · intro t Q ok i j; split_ifs with same
    · subst j; exact (ok.2.1 i).1
    · have h := ok.2.2 i j same; omega

end MathlibExt.GameTheory.WithdrawalTableFiber
