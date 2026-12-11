/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private def sign (b : Bool) : ℤ := if b then 1 else -1
private def whole {k} (v : Fin k → Bool) : ℤ := ∏ j, (1+sign (v j))
private def msg : (k : ℕ) → (Fin k → Bool) → Fin k → ℤ
  | 0, _ => Fin.elim0
  | k+1,v => Fin.cons (whole (v ∘ Fin.succ)) (fun i => sign (v 0)*msg k (v ∘ Fin.succ) i)
private lemma telescope {k} (v : Fin k → Bool) :
    whole v = (∏ j,sign (v j)) + ∑ i,msg k v i := by
  induction k with
  | zero => simp [whole]
  | succ k ih =>
    rw [show whole v=(1+sign (v 0))*whole (v ∘ Fin.succ) by exact Fin.prod_univ_succ _]
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
    simp only [msg,Fin.cons_zero,Fin.cons_succ, ← mul_sum]
    have h := ih (v ∘ Fin.succ); simp only [Function.comp_apply] at h
    linear_combination sign (v 0)*h
private lemma whole_count {k} (v : Fin k → Bool) : whole v = if ∀ j,v j=true then 2^k else 0 := by
  split_ifs with all
  · simp [whole,sign,all]
  · obtain ⟨i,h⟩ := not_forall.mp all; exact prod_eq_zero (mem_univ i) (by simp [sign,h])
private lemma abs_sign (b : Bool) : |sign b|=1 := by cases b <;> norm_num [sign]
private lemma local_ok {k} (v w : Fin k → Bool) (i : Fin k) :
    |msg k v i| ≤ 2^k ∧ ((∀ j,j≠i → v j=w j) → msg k v i=msg k w i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [msg,Fin.cons_zero]; constructor
      · rw [whole_count]; split <;> simp [pow_succ]
      · intro agree; congr 1; funext j; exact agree _ (Fin.succ_ne_zero _)
    · simp only [msg,Fin.cons_succ,abs_mul,abs_sign,one_mul]
      have H := ih (v ∘ Fin.succ) (w ∘ Fin.succ) j
      constructor
      · exact H.1.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      · intro agree
        rw [agree 0 (Fin.succ_ne_zero j).symm,H.2 (fun a ne => agree _ (by simpa using ne))]

/-- **One visible-row message per player recovers a short block's intersection size.**
A Boolean matrix has $k$ rows and $n$ columns, with $2n<2^k$. Each of the $k$ players can
send one integer of magnitude at most $n2^k$ without seeing their own row. The sum of the
messages differs from $2^k$ times the number of all-one columns by at most $n$. Thus a
single decoder recovers the exact intersection size from the messages. Longer inputs can
use these messages separately on each short block.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Claim 4.1 and its block protocol, pp. 53–54.
The source uses visible weight histograms for short blocks; the integer messages here give
an alternative proof of recovery. -/
theorem forehead_block_intersection (k n : ℕ) (short : 2 * n < 2 ^ k) :
    ∃ (M : Fin k → (Fin k → Fin n → Bool) → ℤ) (decode : ℤ → ℕ),
      (∀ i X Y, (∀ j,j≠i → X j=Y j) → M i X=M i Y) ∧
      ∀ X, let C := (univ.filter fun a => ∀ j,X j a=true).card
           (∀ i, |M i X| ≤ (n:ℤ)*2^k) ∧ |(2:ℤ)^k*C-∑ i,M i X| ≤ n ∧ decode (∑ i,M i X)=C := by
  classical
  let M (i : Fin k) (X : Fin k → Fin n → Bool) := ∑ a,msg k (fun j => X j a) i
  let D (z : ℤ) := ((z+(n:ℤ))/(2:ℤ)^k).toNat
  refine ⟨M,D,fun i X Y agree => sum_congr rfl fun a _ => (local_ok _ _ i).2
    (fun j ne => congrFun (agree j ne) a),?_⟩
  intro X C; have eq : (2:ℤ)^k*C = (∑ a,∏ j,sign (X j a)) + ∑ i,M i X := by
    rw [show (2:ℤ)^k*C=∑ a,whole (fun j => X j a) by
      simp [whole_count,C,sum_ite,mul_comm]]
    simp_rw [telescope,sum_add_distrib]; dsimp only [M]
    rw [sum_comm (f := fun a i => msg k (fun j => X j a) i)]
  have err : |(2:ℤ)^k*C-∑ i,M i X| ≤ n := by
    rw [eq,add_sub_cancel_right]; apply (abs_sum_le_sum_abs ..).trans
    simp [abs_prod,abs_sign]
  refine ⟨?_,err,?_⟩
  · intro i; apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _a : Fin n, (2:ℤ)^k := sum_le_sum fun a _ => (local_ok _ (fun j => X j a) i).1
         _ = _ := by simp
  obtain ⟨l,u⟩ := abs_le.mp err; have pos : 0<(2:ℤ)^k := by positivity
  have sz : 2*(n:ℤ)<(2:ℤ)^k := by exact_mod_cast short
  have div : ((∑ i,M i X)+(n:ℤ))/(2:ℤ)^k = C := by
    apply le_antisymm
    · apply Int.le_of_lt_add_one; apply (Int.ediv_lt_iff_lt_mul pos).mpr; nlinarith
    · apply (Int.le_ediv_iff_mul_le pos).mpr; nlinarith
  simp [D,div]

end MathlibExt.Computability.CommunicationComplexity
