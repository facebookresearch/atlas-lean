/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Positional reconstruction from a one-deletion deck

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan models aligned words under substitutions. The
complete deletion deck here is a different observation channel and is not a single deletion trace.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DeletionDeckPositionRecovery
open Finset

/-- **A column sum of the complete deletion deck.** Regard the first $n$ bits of a
sequence as the sent word. Delete each of its positions once and count how many shortened
words have a one at index $j$. Only columns strictly below $n-1$ are observed. Identical
shortened words contribute with multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines codes on aligned positions. This
observation sums over deletions at every possible position rather than comparing substitution
distances. -/
def column (x : ℕ → Bool) (n j : ℕ) :=
  ∑ d ∈ range n,if (if d ≤ j then x (j+1) else x j) then 1 else 0

/-- **Closed formula and endpoint reconstruction.** For a binary word of length at
least three, deck column sums alone identify every original bit. The first column gives
unequal positive coefficients to the first two bits, so its value determines the first
bit. Once a bit is known, the next column determines its successor even if the two weights
there are equal. The length restriction matters: words $01$ and $10$ have identical
one-column decks. Sequence values outside the word are unconstrained.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. The textbook's aligned-word setting provides the finite
alphabet model. This reconstruction from a complete deck of shortened words is derived here, not
single-deletion correction. -/
theorem reconstruct (n : ℕ) (big : 3 ≤ n) (x y : ℕ → Bool) :
    (∀ j,j+1<n → column x n j=(j+1)*(x (j+1)).toNat+(n-(j+1))*(x j).toNat) ∧
      ((∀ j,j+1<n → column x n j=column y n j) ↔ ∀ i,i<n → x i=y i) := by
  have formula (v : ℕ → Bool) j (le : j+1 ≤ n) : column v n j=
      (j+1)*(v (j+1)).toNat+(n-(j+1))*(v j).toNat := by
    have term d : (if (if d ≤ j then v (j+1) else v j) then 1 else 0)=
        if d ≤ j then (v (j+1)).toNat else (v j).toNat := by
      by_cases h : d ≤ j
      · rw [ite_eq_left h,ite_eq_left h]; cases v (j+1) <;> rfl
      · rw [ite_eq_right h,ite_eq_right h]; cases v j <;> rfl
    have front : (range n).filter (fun d ↦ d ≤ j)=range (j+1) := by ext i; simp; omega
    have back : (range n).filter (fun d ↦ ¬d ≤ j)=range n \ range (j+1) := by ext i; simp
    simp only [column]; simp_rw [term]; rw [sum_ite,front,back]; simp [card_sdiff_of_subset
      (show range (j+1) ⊆ range n from range_mono le)]
  refine ⟨fun j hj ↦ formula x j (by omega),⟨?_,?_⟩⟩
  · intro h; have first := h 0 (by omega)
    rw [formula x 0 (by omega),formula y 0 (by omega)] at first
    have start : x 0=y 0 := by
      cases a : x 0 <;> cases b : y 0 <;> cases c : x 1 <;> cases d : y 1 <;>
        simp [a,b,c,d] at first ⊢ <;> omega
    intro i hi; induction i with
    | zero => exact start
    | succ j ih =>
      have p := ih (by omega); have q := h j hi
      rw [formula x j (by omega),formula y j (by omega),p] at q
      cases a : x (j+1) <;> cases b : y (j+1) <;> simp [a,b] at q ⊢
  · intro h j hj; rw [formula x j (by omega),formula y j (by omega),h j (by omega),h (j+1) hj]

end MathlibExt.InformationTheory.DeletionDeckPositionRecovery
