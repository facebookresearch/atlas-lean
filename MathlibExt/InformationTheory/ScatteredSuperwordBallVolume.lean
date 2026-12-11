/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Volume of an insertion-only word ball

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan defines fixed-length substitution balls. Here
insertions can shift coordinates and embeddings are not counted more than once; the distinct
superword volume is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ScatteredSuperwordBallVolume
open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Count missed superwords.** Among all words of a specified length on a finite
alphabet, count the ones that do not contain the parent as a scattered subsequence. This
counts distinct observations, not insertion scripts or choices of embedding indices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. The source uses fixed-length substitution balls. The
complement count here is for arbitrary inserted symbols. -/
def missed (x : List A) (n : ℕ) := #{w : Fin n → A | ¬x.Sublist (List.ofFn w)}

private lemma headStep (a : A) (x : List A) (n : ℕ) :
    missed (a::x) (n+1) = missed x n+(Fintype.card A-1)*missed (a::x) n := by
  classical
  unfold missed; simp only [card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ A)),Fintype.sum_prod_type]
  have ex (b : A) (w : Fin n → A) : (a::x).Sublist (List.ofFn (Fin.cons b w)) ↔
      if b=a then x.Sublist (List.ofFn w) else (a::x).Sublist (List.ofFn w) := by
    rw [List.ofFn_cons]; by_cases h : b=a
    · simp [h]
    · rw [ite_eq_right h,List.sublist_cons_iff]; simp [Ne.symm h]
  have row (b : A) :
      (∑ w : Fin n → A, if ¬(a::x).Sublist (List.ofFn (Fin.cons b w)) then 1 else 0) =
      if b=a then missed x n else missed (a::x) n := by
    by_cases h : b=a <;> simp only [ex,h,ite_false,ite_true,missed,card_filter]
  change (∑ b : A, ∑ w : Fin n → A, if ¬(a::x).Sublist (List.ofFn (Fin.cons b w)) then 1 else 0) = _
  simp_rw [row]; rw [← sum_erase_add univ _ (mem_univ a)]
  rw [sum_congr rfl (fun b hb ↦ ite_eq_right (ne_of_mem_erase hb)),sum_const]
  simp [missed,card_filter,add_comm]

private def weight (q n k : ℕ) := n.choose k*(q-1)^(n-k)

private lemma pascal (q n k : ℕ) : weight q (n+1) (k+1)=weight q n k+(q-1)*weight q n (k+1) := by
  unfold weight; rw [Nat.choose_succ_succ,Nat.add_sub_add_right,add_mul]; congr 1
  by_cases lt : k<n
  · rw [show n-k=n-(k+1)+1 by omega,pow_succ]; ring
  · simp [Nat.choose_eq_zero_of_lt (show n<k+1 by omega)]

/-- **Exact insertion-ball complement.** For a finite alphabet with $q$ symbols and a
parent of length $m$, the number of missed length-$n$ words is a binomial lower tail in
unnormalized form. Consequently the insertion ball has size $q^n$ minus this count. This
works for repeated symbols and for $m>n$, when the whole candidate space is missed. Scanning
greedily for the next required letter has one matching choice and $q-1$ nonmatching choices
at each step, regardless of the letter itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. The book relates ordinary Hamming distance to
worst-case substitutions. The exact distinct-superword enumerator is derived here for the
insertion-only channel. -/
theorem volume (x : List A) (n : ℕ) :
    missed x n = ∑ k ∈ range x.length,n.choose k*(Fintype.card A-1)^(n-k) := by
  change missed x n=∑ k ∈ range x.length,weight (Fintype.card A) n k
  induction n generalizing x with
  | zero => cases x with
            | nil => simp [missed]
            | cons a x => simp only [List.length_cons,sum_range_succ']; simp [missed,weight]
  | succ n ih =>
    cases x with
    | nil => simp [missed]
    | cons a x =>
      rw [headStep,ih,ih]; simp only [List.length_cons]
      rw [sum_range_succ' (fun k ↦ weight _ (n+1) k)]; simp_rw [pascal,sum_add_distrib,← mul_sum]
      have z : weight (Fintype.card A) (n+1) 0=(Fintype.card A-1)*weight (Fintype.card A) n 0 := by
        simp [weight,pow_succ,mul_comm]
      rw [z,sum_range_succ' (fun k ↦ weight _ n k)]; ring

end MathlibExt.InformationTheory.ScatteredSuperwordBallVolume
