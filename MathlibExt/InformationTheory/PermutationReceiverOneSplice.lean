/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# A bijective receiver between cyclic permutation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
coordinates. Here counts are used and a receiver must itself use each symbol once.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PermutationReceiverOneSplice
open Finset

/-- **Permutation word closing a suffix of a single successor cycle.** Index the
cycle by the integers from zero through $n$. Start forwarding at $k$, send all
subsequent nonterminal indices to their successor, and return from the last
index to $k$. Before $k$ the word is the identity. Values outside the indexed
interval are irrelevant to the code.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures relative disagreement of codewords. This
single-exception bijective receiver and its finite-word indexing are defined here. -/
def splice (n k j : ℕ) := if j<k then j else if j<n then j+1 else k

/-- **One nonparental return forces the entire received suffix cycle.** The two
parents are the identity and the forward cyclic shift on $n+1$ symbols. At the
last index a competing word uses an interior label $0<k<n$, hence neither
parental symbol. At every other index it uses one of the two parental choices.
It uses every label exactly once precisely when it is the specified suffix
cycle. The two resulting disagreement counts are $n+1-k$ and $k+1$. Thus to
place the exception at a given last coordinate and prescribe a landing is to
fix the whole receiver, not merely to prescribe its Hamming distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines Hamming distance as a fraction of differing sites.
The counts and forced contiguous form with one exceptional landing are proved here. -/
theorem forced (n k : ℕ) (lo : 0 < k) (hi : k < n) :
    let sx := fun i : ℕ ↦ if i<n then i+1 else 0
    let legal := fun f : ℕ → ℕ ↦ (∀ i≤n,f i≤n) ∧ (∀ i≤n,∀ j≤n,f i=f j → i=j) ∧
      ∀ j≤n,∃ i≤n,f i=j
    (∀ f : ℕ → ℕ,f n=k → (∀ i<n,f i=i ∨ f i=i+1) →
      (legal f ↔ ∀ i≤n,f i=splice n k i)) ∧
      ((range (n+1)).filter (fun i ↦ splice n k i≠i)).card=n+1-k ∧
      ((range (n+1)).filter (fun i ↦ splice n k i≠sx i)).card=k+1 := by
  intro sx legal
  have perm : legal (splice n k) := by
    refine ⟨?_,?_,?_⟩
    · intro i h; dsimp [splice]; split_ifs <;> omega
    · intro i ni j nj eq; dsimp [splice] at eq; split_ifs at eq <;> omega
    · intro j jn; by_cases small : j<k
      · exact ⟨j,jn,by simp [splice,small]⟩
      · by_cases equal : j=k
        · exact ⟨n,le_rfl,by simp [splice,show ¬n<k by omega,equal]⟩
        · refine ⟨j-1,by omega,?_⟩; dsimp [splice]; split_ifs <;> omega
  constructor
  · intro f last choices; constructor
    · intro good; have low : ∀ i,i<k → f i=i := by
        intro i; induction i using Nat.strong_induction_on with
        | ind i ih =>
          intro small; obtain ⟨j,jn,out⟩ := good.2.2 i (by omega)
          by_cases term : j=n
          · subst j; omega
          · rcases choices j (by omega) with fixed|step
            · have eq : j=i := by omega
              simpa only [eq] using fixed
            · have h := ih j (by omega) (by omega); omega
      have high : ∀ i, k ≤ i → i < n → f i=i+1 := by
        intro i; induction i using Nat.strong_induction_on with
        | ind i ih =>
          intro small big; rcases choices i big with fixed|step
          · by_cases eq : i=k
            · have z := good.2.1 i big.le n le_rfl (fixed.trans (eq.trans last.symm)); omega
            · have pred := ih (i-1) (by omega) (by omega) (by omega)
              have z := good.2.1 (i-1) (by omega) i big.le (by omega); omega
          · exact step
      intro i h; dsimp only [splice]; split_ifs with a b
      · exact low i a
      · exact high i (by omega) b
      · simpa only [show i=n by omega] using last
    · intro eq; refine ⟨fun i ni ↦ eq i ni ▸ perm.1 i ni,?_,?_⟩
      · intro i ni j nj h; exact perm.2.1 i ni j nj (by simpa only [←eq i ni,←eq j nj] using h)
      · intro j nj; obtain ⟨i,ni,h⟩ := perm.2.2 j nj; exact ⟨i,ni,(eq i ni).trans h⟩
  · have left : (range (n+1)).filter (fun i ↦ splice n k i≠i)=Ico k (n+1) := by
      ext i; rw [Finset.mem_filter,Finset.mem_Ico,Finset.mem_range]
      dsimp only [splice]; split_ifs <;> omega
    have right : (range (n+1)).filter (fun i ↦ splice n k i≠sx i)=insert n (range k) := by
      ext i; rw [Finset.mem_filter,Finset.mem_insert]; simp only [Finset.mem_range]
      dsimp only [sx,splice]; split_ifs <;> omega
    rw [left,right,Nat.card_Ico,card_insert_of_notMem (by simpa using hi.le : n∉range k),
      card_range]; exact ⟨rfl,rfl⟩

end MathlibExt.InformationTheory.PermutationReceiverOneSplice
