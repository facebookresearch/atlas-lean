/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-!
# Boundary coordinates for prefix-flip errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan treats ordinary symbol
substitutions and distinguishability of observations. A whole prefix costs one here, so the
relevant disagreements are in boundary rather than symbol coordinates.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PrefixFlipBoundaryDecoding
open Finset
open scoped symmDiff

/-- **Positions at which the mismatch pattern changes.** For a length $n$ and a word
$x : \mathbb{N} \to \mathrm{Bool}$, the set of positions $i < n$ with $x(i) \ne x(i+1)$. The caller
supplies the terminal bit $x(n)$: nothing is appended to the word. Read $x$ as a mismatch pattern
(true where the observation differs from the transmitted bit); flipping the prefix ending at $k$
changes only whether $k$ is in this set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. The source counts symbol mismatches.
These derivative coordinates correspond instead to whole-prefix operations. -/
def boundary (n : ℕ) (x : ℕ → Bool) := (range n).filter (fun i ↦ x i ≠ x (i+1))

/-- **Mismatch word of a flip set.** For a finite set $S$ of prefix endpoints, bit $i$ is true
exactly when an odd number of elements $k \in S$ satisfy $i \le k$. A prefix is indexed by its last
coordinate, and $S$ holds the endpoints remaining after cancellation: two flips at the same
endpoint cancel, so neither is kept in $S$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan describes received words under
substitutions. This parity-of-prefixes rule models a different error geometry. -/
def pattern (S : Finset ℕ) (i : ℕ) := decide ((S.filter (fun k ↦ i ≤ k)).card%2=1)

/-- **The boundary transform and `pattern` are mutually inverse.** For every $n$: every finite
set $S \subseteq \{0, \dots, n-1\}$ satisfies `boundary n (pattern S) = S`; and every word $x$ with
$x(n)$ false satisfies `pattern (boundary n x) i = x i` for all $i \le n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. The source measures ordinary Hamming
distance. The inverse endpoint transform and the induced prefix-error weight are derived here. -/
theorem invert (n : ℕ) :
    (∀ S ⊆ range n,boundary n (pattern S)=S) ∧
      ∀ x : ℕ → Bool,x n=false → ∀ i ≤ n,pattern (boundary n x) i=x i := by
  have step (S : Finset ℕ) i : (pattern S i ≠ pattern S (i+1)) ↔ i ∈ S := by
    have set : S.filter (fun k ↦ i ≤ k)=if i ∈ S then insert i (S.filter (fun k ↦ i+1 ≤ k))
        else S.filter (fun k ↦ i+1 ≤ k) := by
      ext k; by_cases h : i ∈ S <;> simp [h] <;> grind
    have no : i ∉ S.filter (fun k ↦ i+1 ≤ k) := by simp
    by_cases h : i ∈ S
    · apply (iff_true_right h).mpr; unfold pattern; rw [set,ite_eq_left h,card_insert_of_notMem no]
      simp only [ne_eq,decide_eq_decide]; omega
    · rw [iff_false_right h]; unfold pattern; rw [set,ite_eq_right h]; simp
  constructor
  · intro S h; ext i; simp only [boundary,mem_filter,step]; exact ⟨And.right,fun e ↦ ⟨h e,e⟩⟩
  · intro x last i hi
    have go (j : ℕ) (h : j ≤ n) : pattern (boundary n x) (n-j)=x (n-j) := by
      induction j with
      | zero => simp only [Nat.sub_zero,last]; unfold pattern
                have e : ((boundary n x).filter (fun k ↦ n ≤ k))=∅ := filter_eq_empty_iff.mpr (by
                  intro k hk; have le := mem_range.mp (mem_filter.mp hk).1; omega)
                simp [e]
      | succ j ih =>
        let k := n-(j+1); have s : k+1=n-j := by dsimp [k]; omega
        have p := step (boundary n x) k; have m : k ∈ boundary n x ↔ x k ≠ x (k+1) := by
          simp only [boundary,mem_filter,mem_range]; have lt : k<n := by dsimp [k]; omega
          simp [lt]
        have z : pattern (boundary n x) (k+1)=x (k+1) := s ▸ ih (by omega)
        change pattern (boundary n x) k=x k; rw [m,z] at p
        have bo (a b c : Bool) : (a ≠ c ↔ b ≠ c) → a=b := by decide +revert
        exact bo _ _ _ p
    simpa [Nat.sub_sub_self hi] using go (n-i) (Nat.sub_le ..)

/-- **Overlap of closed prefix-error budgets.** In boundary coordinates encode two
words by their change sets. A common observation can be reached within budgets $r,s$ iff
the number of boundary disagreements is at most $r+s$. The criterion counts prefix operations,
not individual disagreeing symbols. A witness can be obtained by allocating a subset of
the boundary disagreements to the first word and the rest to the second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Proposition 5.5 uses common received
words to discuss ordinary decoding. The closed-budget overlap here applies to the boundary
transform for prefix flips. -/
theorem overlap (A B : Finset ℕ) (r s : ℕ) :
    (∃ C : Finset ℕ,(A ∆ C).card ≤ r ∧ (C ∆ B).card ≤ s) ↔ (A ∆ B).card ≤ r+s := by
  classical
  constructor
  · rintro ⟨C,a,b⟩; have sub : A ∆ B ⊆ (A ∆ C) ∪ (C ∆ B) := by
      intro i h; simp only [mem_symmDiff,mem_union] at *; tauto
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add a b))
  · intro h; let D := A ∆ B
    obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (s := D) (Nat.min_le_right r D.card)
    refine ⟨A ∆ T,?_,?_⟩
    · have e : A ∆ (A ∆ T)=T := by ext i; simp only [mem_symmDiff]; tauto
      rw [e,ct]; omega
    · have e : (A ∆ T) ∆ B=D \ T := by
        ext i; have hs : i ∈ T → i ∈ D := fun h ↦ sub h; dsimp [D] at *
        simp only [mem_symmDiff,mem_sdiff] at *; tauto
      rw [e,card_sdiff_of_subset sub,ct]; change D.card ≤ r+s at h; omega

end MathlibExt.InformationTheory.PrefixFlipBoundaryDecoding
