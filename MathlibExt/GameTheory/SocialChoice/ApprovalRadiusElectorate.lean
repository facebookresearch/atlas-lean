/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Reading a finite electorate from varying approval radii -/

@[expose] public section
namespace MathlibExt.GameTheory.ApprovalRadiusElectorate
open Finset

/-- **Lead in a spatial approval poll at a common integer radius.** The candidates are
at zero and two. Voters sit on the exterior rays; at distance $i$ from their nearer
candidate there are $a_i$ left voters and $b_i$ right voters, both natural numbers.
A vote contributes to the lead when it approves the nearer name but not yet the other.
Thus a voter in cell $i$ affects exactly the polls at radii $i$ and $i+1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes ballot
aggregation. The exterior geometry and the radius experiment are specified here. -/
def margin (a b : ℕ → ℕ) : ℕ → ℤ
  | 0 => (a 0:ℤ) - b 0
  | k + 1 => (a (k + 1):ℤ) - b (k + 1) + ((a k:ℤ) - b k)

/-- **An observed approval path fixes a parity class of possible electorate sizes.**
Fix a positive number $n$ of available distance cells on each ray, indexed from zero
through $n-1$, and arbitrary integer leads $s_0,\ldots,s_n$ observed at every radius
through $n$. Recover signed cell differences by subtracting the preceding difference
from the next lead. The last lead is a consistency check: the recovered difference at
$n$ must vanish. If that check passes, the attainable finite headcounts are exactly
the sum of the absolute recovered differences below $n$, plus any nonnegative even
number. The same integer headcounts must realize the entire path, not each lead alone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns aggregating
voter preferences. The attainable electorate sizes for the radius data are proved here. -/
theorem rosters (n : ℕ) (many : 0 < n) (s : ℕ → ℤ) :
    let d : ℕ → ℤ := fun i => Nat.rec (motive := fun _ => ℤ) (s 0) (fun j x => s (j + 1) - x) i
    let M := ∑ i ∈ range n, (d i).natAbs
    ∀ N : ℕ, (∃ a b : ℕ → ℕ, (∀ i, n ≤ i → a i=0 ∧ b i=0) ∧
      (∀ i≤n, margin a b i=s i) ∧ (∑ i ∈ range n, (a i + b i))=N) ↔
      d n=0 ∧ ∃ k : ℕ, N=M + 2 * k := by
  intro d M N; have step i : d (i + 1)=s (i + 1) - d i := rfl
  constructor
  · rintro ⟨a, b, tail, fit, rfl⟩
    have recover i (hi : i≤n) : d i=(a i:ℤ) - b i := by
      induction i with
      | zero => exact (fit 0 (by omega)).symm
      | succ i ih => rw [step, ih (by omega),← fit _ hi]; dsimp [margin]; ring
    refine ⟨?_,∑ i ∈ range n, min (a i) (b i), ?_⟩
    · rw [recover n le_rfl, (tail n le_rfl).1, (tail n le_rfl).2]; simp
    · have one i (hi : i ∈ range n) : a i + b i=(d i).natAbs + 2 * min (a i) (b i) := by
        rw [recover i (mem_range.mp hi).le]; omega
      dsimp [M]; rw [mul_sum,← sum_add_distrib]; exact sum_congr rfl one
  · rintro ⟨endpt, k, rfl⟩
    let A := fun i => if i<n then (d i).toNat + (if i=0 then k else 0) else 0
    let B := fun i => if i<n then (-d i).toNat + (if i=0 then k else 0) else 0
    have dif i (hi : i≤n) : (A i:ℤ) - B i=d i := by
      rcases lt_or_eq_of_le hi with lt|eq
      · dsimp [A, B]; rw [ite_eq_left lt, ite_eq_left lt]; omega
      · subst i; simp [A, B, endpt]
    refine ⟨A, B, ?_, ?_, ?_⟩
    · intro i hi; simp [A, B, not_lt.mpr hi]
    · intro i hi; cases i with
      | zero => exact dif 0 (by omega)
      | succ j => change ((A (j + 1):ℤ) - B (j + 1)) + ((A j:ℤ) - B j)=_
                  rw [dif _ hi, dif _ (by omega), step]; ring
    · have one i (hi : i ∈ range n) : A i + B i=(d i).natAbs + (if i=0 then 2 * k else 0) := by
        dsimp [A, B]; rw [ite_eq_left (mem_range.mp hi), ite_eq_left (mem_range.mp hi)]
        split_ifs <;> omega
      rw [sum_congr rfl one, sum_add_distrib]; simp [M, many]

end MathlibExt.GameTheory.ApprovalRadiusElectorate
