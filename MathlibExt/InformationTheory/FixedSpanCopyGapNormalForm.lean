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
# Zero gaps under fixed-span block duplication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and received words, pp. 132–134. Vadhan models received words at indexed
coordinates. The tandem-copy operation and gap-budget criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedSpanCopyGapNormalForm
open Finset

/-- **Copy a block and insert its duplicate immediately after it.** The block
starts at $c$ and has length $k$. At and beyond the insertion point the output reads
from $k$ positions earlier. The formula applies to the finite word by restricting to its
new length and assumes the source block lies within the original word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and received words, pp. 132–134. Vadhan uses words indexed by positions. The
fixed-span duplication operation is defined here. -/
def copy (x : ℕ → ℤ) (c k i : ℕ) := if i < c+k then x i else x (i-k)

/-- **Fixed-span descendants have a unique shortest common gap inventory.** A
copy preserves the first $k$ symbols and inserts $k$ zeros at position $c$ in the lag-$k$
differences. For words with the same initial symbols and nonzero difference markers, use
the zero-gap lengths as coordinates. Each copy extends one chosen gap by $k$. Two inventories
can meet exactly when their residues match in every gap. Their coordinatewise maximum
attains both minimum copy counts simultaneously. This includes gaps with no initial zeros.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and received words, pp. 132–134. Vadhan describes finite message words and
errors. The difference-coordinate action and sharp two-budget criterion for tandem copies are
proved here. -/
theorem normal (x : ℕ → ℤ) (c k : ℕ) (width : 0 < k) {I : Type*} [Fintype I] (u v : I → ℕ) :
    let diff := fun (y : ℕ → ℤ) i ↦ y (i+k)-y i
    let C := copy x c k
    let top := fun i ↦ max (u i) (v i)
    let need := fun (w : I → ℕ) ↦ ∑ i,(top i-w i)/k
    (∀ i,i < k → C i=x i) ∧
      (∀ i,diff C i=if i < c then diff x i else if i < c+k then 0 else diff x (i-k)) ∧
      ∀ A B : ℕ,(∃ a b : I → ℕ,(∀ i,u i+k*a i=v i+k*b i) ∧ (∑ i,a i) ≤ A ∧ (∑ i,b i) ≤ B) ↔
        (∀ i,u i%k=v i%k) ∧ need u ≤ A ∧ need v ≤ B := by
  classical
  intro diff C top need
  refine ⟨fun i h ↦ ite_eq_left (by omega : i < c+k),?_,?_⟩
  · intro i; dsimp only [diff,C,copy]; by_cases before : i < c
    · have a : i+k < c+k := by omega
      have b : i < c+k := by omega
      rw [ite_eq_left a,ite_eq_left b,ite_eq_left before]
    · have a : ¬i+k < c+k := by omega
      rw [ite_eq_right a,Nat.add_sub_cancel,ite_eq_right before]
      by_cases b : i < c+k
      · rw [ite_eq_left b,ite_eq_left b,sub_self]
      · rw [ite_eq_right b,ite_eq_right b,Nat.sub_add_cancel (by omega : k ≤ i)]
  · intro A B; constructor
    · rintro ⟨a,b,eq,la,lb⟩; refine ⟨?_,?_,?_⟩
      · intro i; have e := congrArg (fun n ↦ n%k) (eq i); simpa using e
      · apply le_trans _ la; apply sum_le_sum; intro i _
        apply (Nat.div_le_iff_le_mul_add_pred width).mpr
        have h : top i ≤ u i+k*a i := max_le (by omega) ((eq i).symm ▸ Nat.le_add_right ..)
        have e := Nat.mul_comm k (a i); omega
      · apply le_trans _ lb; apply sum_le_sum; intro i _
        apply (Nat.div_le_iff_le_mul_add_pred width).mpr
        have h : top i ≤ v i+k*b i := max_le ((eq i) ▸ Nat.le_add_right ..) (by omega)
        have e := Nat.mul_comm k (b i); omega
    · rintro ⟨res,la,lb⟩; refine ⟨fun i ↦ (top i-u i)/k,fun i ↦ (top i-v i)/k,?_,la,lb⟩
      intro i; have fill (m n : ℕ) (le : m ≤ n) (r : m%k=n%k) : m+k*((n-m)/k)=n := by
        have M := Nat.mod_add_div m k; have N := Nat.mod_add_div n k
        have h : k*(n/k-m/k)=n-m := by rw [Nat.mul_sub]; omega
        rw [← h,Nat.mul_div_cancel_left _ width]; omega
      rcases le_total (u i) (v i) with e|e
      · dsimp only [top]; rw [max_eq_right e,fill _ _ e (res i),Nat.sub_self,
          Nat.zero_div,mul_zero,add_zero]
      · dsimp only [top]; rw [max_eq_left e,fill _ _ e (res i).symm,Nat.sub_self,
          Nat.zero_div,mul_zero,add_zero]

end MathlibExt.InformationTheory.FixedSpanCopyGapNormalForm
