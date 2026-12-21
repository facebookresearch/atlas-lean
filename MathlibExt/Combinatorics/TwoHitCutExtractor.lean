/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Balanced pair reports across a hidden cut

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§6.1.1, pp. 167–168. Vadhan describes independent bits with a single common unknown bias. The
finite two-mark condition and its optimal throughput are proved here.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.TwoHitCutExtractor

private def hit (o : Option Bool) (b : Bool) : ℕ := if o = some b then 1 else 0

private def col (f : ℕ → ℕ → Option Bool) (j : ℕ) (b : Bool) :=
  ∑ i ∈ Finset.range j, hit (f i j) b

/-- **Number of reported bits on pairs in an initial segment.**
For a reporting rule on pairs of positions, count the pairs $i<j<k$ whose output equals
the specified bit. An abstention contributes nothing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§6.1.1, pp. 167–168. Vadhan describes unbiased bit extraction. This count for a fixed pair-report
rule is defined here. -/
def triangleCount (f : ℕ → ℕ → Option Bool) (k : ℕ) (b : Bool) : ℕ :=
  ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, if f i j = some b then 1 else 0

private theorem count_cols (f : ℕ → ℕ → Option Bool) (k : ℕ) (b : Bool) :
    triangleCount f k b = ∑ j ∈ Finset.range k, col f j b := rfl

private def rev (f : ℕ → ℕ → Option Bool) (N i j : ℕ) := f (N-1-j) (N-1-i)

/-- **Fairness on both sides of every cut.**
An input has two marked positions $i<j$ among $N$ slots. A deterministic rule returns a
bit or abstains. For every cut, within the pairs wholly before it, the two output counts
agree; the same holds for the pairs wholly after it, counted in reverse order. As the
whole triangle balances too, the crossing pairs then balance by subtraction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§6.1.1, pp. 167–168. Vadhan describes the equal-bias independent coin model. The two-mark cut
condition is defined here. -/
def fair (N : ℕ) (f : ℕ → ℕ → Option Bool) : Prop :=
  ∀ k ≤ N, triangleCount f k false = triangleCount f k true ∧
    triangleCount (fun i j ↦ f (N - 1 - j) (N - 1 - i)) k false =
      triangleCount (fun i j ↦ f (N - 1 - j) (N - 1 - i)) k true

private def tile (i j : ℕ) : Option Bool :=
  if i / 2 = j / 2 then none else some (decide (i % 2 = j % 2))

private theorem paired (k j : ℕ) (hk : k ≤ j / 2) (b : Bool) :
    ∑ i ∈ Finset.range (2*k), hit (tile i j) b = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₂ : (2*k+1)/2 ≠ j/2 := by omega
    have h₃ : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (by omega)]
    have z : (2*k)%2=0 := by omega
    have o : (2*k+1)%2=1 := by omega
    rcases h₃ with h | h <;> cases b <;> simp [tile, h₂, z, o, h, hit, show k ≠ j/2 by omega]

private theorem col_tile (j : ℕ) (b : Bool) : col tile j b = j/2 := by
  unfold col
  have h := paired (j/2) j le_rfl b
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with e | e
  · simpa only [← e] using h
  · calc
      _ = ∑ i ∈ Finset.range (2*(j/2)+1), hit (tile i j) b := by rw [← e]
      _ = _ := by
        rw [Finset.sum_range_succ, h]; simp [tile, hit]

private theorem rev_tile {n i j : ℕ} (hi : i < j) (hj : j < 2 * n) :
    rev tile (2*n) i j = tile i j := by
  unfold rev tile
  have a : (2*n-1-j)/2 = n-1-j/2 := by omega
  have b : (2*n-1-i)/2 = n-1-i/2 := by omega
  have c : (n-1-j/2 = n-1-i/2) ↔ i/2 = j/2 := by omega
  have d : (2*n-1-j)%2 = (2*n-1-i)%2 ↔ i%2=j%2 := by omega
  simp only [a, b, c, d]

private theorem cap {f : ℕ → ℕ → Option Bool} {j : ℕ}
    (e : col f j false = col f j true) : col f j false ≤ j/2 := by
  have t : col f j false + col f j true ≤ j := calc
    _ = ∑ i ∈ Finset.range j, (hit (f i j) false + hit (f i j) true) := by
      simp only [col, Finset.sum_add_distrib]
    _ ≤ ∑ _i ∈ Finset.range j, 1 := by
      apply Finset.sum_le_sum; intro i _; cases h : f i j with
      | none => simp [hit]
      | some b => cases b <;> simp [hit]
    _ = _ := by simp
  omega

/-- **The exact throughput for two marks survives an unknown cut.**
Among the pairs of marked positions in $2n$ slots, a rule fair on both sides of every
cut can return either specified bit on at most $n(n-1)$ pairs. A single rule attains
the bound for both bits simultaneously for every cut.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3,
§6.1.1, pp. 167–168. Vadhan describes extracting a bit from independent trials of one bias. The
sharp two-mark cut bound is proved here. -/
theorem throughput (n : ℕ) :
    let count := fun (f : ℕ → ℕ → Option Bool) (b : Bool) ↦ triangleCount f (2*n) b
    (∀ f, fair (2*n) f → ∀ b, count f b ≤ n*(n-1)) ∧
    (∃ f, fair (2*n) f ∧ ∀ b, count f b = n*(n-1)) := by
  dsimp only
  have total (k : ℕ) : ∑ j ∈ Finset.range (2*k), j/2 = k*(k-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [show (2*k+1)/2 = k by omega, show (2*k)/2 = k by omega]; cases k <;> simp; ring
  constructor
  · intro f hf b; rw [count_cols, ← total]
    apply Finset.sum_le_sum; intro j hj; have hj' := Finset.mem_range.mp hj
    have l := (hf j (by omega)).1; have r := (hf (j+1) (by omega)).1
    simp only [count_cols, Finset.sum_range_succ] at l r
    have e : col f j false = col f j true := by omega
    cases b <;> simpa only [← e] using cap e
  · refine ⟨tile, ?_, ?_⟩
    · intro k hk; constructor
      · simp only [count_cols, col_tile]
      · have eq (j : ℕ) (hj : j < k) (b : Bool) : col (rev tile (2*n)) j b = j/2 := by
          rw [← col_tile j b]; unfold col; apply Finset.sum_congr rfl; intro i hi
          rw [rev_tile (Finset.mem_range.mp hi) (by omega)]
        change triangleCount (rev tile (2*n)) k false = triangleCount (rev tile (2*n)) k true
        simp only [count_cols]; apply Finset.sum_congr rfl; intro j hj
        rw [eq j (Finset.mem_range.mp hj), eq j (Finset.mem_range.mp hj)]
    · intro b; simpa only [count_cols, col_tile] using total n

end MathlibExt.Combinatorics.TwoHitCutExtractor
