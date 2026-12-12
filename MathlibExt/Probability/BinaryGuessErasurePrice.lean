/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The cost of hiding binary side information

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), average min-entropy and guessing, p. 206. Vadhan asks about the greatest
guessing probability with side information. Selective erasure costs and the two signed price
certificates are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BinaryGuessErasurePrice
open Finset
variable {I : Type*} [Fintype I]

/-- **Best binary guessing weight after selective erasure.** At each side label the
two class weights are $p_i,q_i$. A fraction $e_i$ is erased, independently of class given
the label. A nonerased label permits its own best guess; every erased sample shares one
guess based on the combined class weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), average min-entropy and guessing, p. 206. Vadhan asks for optimal guessing
with side information. The selective-erasure objective is defined here. -/
noncomputable def best (p q e : I → ℝ) :=
  (∑ i,(1-e i)*max (p i) (q i))+max (∑ i,e i*p i) (∑ i,e i*q i)

/-- **A least-cost erasure certificate splits the required guessing loss between the signs.**
For finite nonnegative class weights, an erasure fraction in the unit interval at each
label and a prescribed loss, the actual loss is the smaller erased advantage of the two
classes. For any two nonnegative prices the target loss gives a lower bound on the cost.
A feasible allocation attaining both advantage requirements exactly has minimum cost if
it erases every strictly underpriced site and keeps every strictly overpriced site.
Sites where price equals cost may be partially erased. No normalization of the weights is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), average min-entropy and guessing, p. 206. Vadhan relates guessing
probability and conditional min-entropy. The signed erasure loss and dual cost certificate are
derived here. -/
theorem price (p q c : I → ℝ) (L α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) :
    let u := fun i ↦ max (p i-q i) 0; let v := fun i ↦ max (q i-p i) 0
    let E := fun (e z : I → ℝ) ↦ ∑ i,e i*z i
    let loss := fun e ↦ (∑ i,max (p i) (q i))-best p q e
    let fit := fun e ↦ (∀ i,0 ≤ e i ∧ e i ≤ 1) ∧ L ≤ loss e
    let s := fun i ↦ α*u i+β*v i-c i
    let bound := (α+β)*L-∑ i,max (s i) 0
    (∀ e,loss e=min (E e u) (E e v)) ∧ (∀ e,fit e → bound ≤ E e c) ∧
      ∀ e,fit e → E e u=L → E e v=L → (∀ i,0 < s i → e i=1) → (∀ i,s i < 0 → e i=0) →
        E e c=bound ∧ ∀ f,fit f → E e c ≤ E f c := by
  intro u v E loss fit s bound
  have ident e : loss e=min (E e u) (E e v) := by
    let M := fun i ↦ max (p i) (q i)
    have lin : (∑ i,M i)-(∑ i,(1-e i)*M i)=∑ i,e i*M i := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
    have plus : E e u=(∑ i,e i*M i)-∑ i,e i*q i := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; dsimp [u,M]
      rcases le_total (p i) (q i) with h|h
      · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
    have minus : E e v=(∑ i,e i*M i)-∑ i,e i*p i := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; dsimp [v,M]
      rcases le_total (p i) (q i) with h|h
      · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h)]; ring
    change (∑ i,M i)-((∑ i,(1-e i)*M i)+max (∑ i,e i*p i) (∑ i,e i*q i))=_
    rw [← sub_sub,lin,plus,minus]; simp only [min_def,max_def]; split_ifs <;> linarith
  have primal e : E e c=α*E e u+β*E e v-E e s := by
    dsimp only [E]; rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; dsimp [s]; ring
  have cost e (ok : fit e) : bound ≤ E e c := by
    have l := ok.2; rw [ident,le_min_iff] at l
    have cap : E e s ≤ ∑ i,max (s i) 0 := by
      apply sum_le_sum; intro i _; by_cases h : s i ≤ 0
      · rw [max_eq_right h]; exact mul_nonpos_of_nonneg_of_nonpos (ok.1 i).1 h
      · rw [max_eq_left (le_of_not_ge h)]; exact mul_le_of_le_one_left (le_of_not_ge h) (ok.1 i).2
    rw [primal]; dsimp [bound]; nlinarith only [cap,mul_le_mul_of_nonneg_left l.1 ha,
      mul_le_mul_of_nonneg_left l.2 hb]
  refine ⟨ident,cost,?_⟩; intro e _ left right take drop
  have tight : E e s=∑ i,max (s i) 0 := by
    apply sum_congr rfl; intro i _; rcases lt_trichotomy (s i) 0 with h|h|h
    · simp [drop i h,max_eq_right h.le]
    · simp [h]
    · simp [take i h,max_eq_left h.le]
  have eq : E e c=bound := by rw [primal,left,right,tight]; dsimp only [bound]; ring
  exact ⟨eq,fun f hf ↦ eq.trans_le (cost f hf)⟩

end MathlibExt.Probability.BinaryGuessErasurePrice
