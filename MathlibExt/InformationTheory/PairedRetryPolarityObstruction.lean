/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A deterministic retry schedule needs two kinds of balance to match fair pairs.**
Two modes have failure chances $a<b$ in one persistent channel class and $b,a$ in the other,
with $0<a<b<1$. Pay one per attempted transmission and stop on success or at $2n$ attempts.
At even prefixes of length $2k$ write $i_k,j_k$ for the numbers of the two modes already
used; let $e_k$ say that the next attempt is the first mode. The benchmark is the mean bill
from using both modes in each pair in independently fair order. A deterministic schedule
costs no more than this benchmark in both classes exactly when every measured even prefix
is balanced and the geometric weights $(ab)^k$ split equally between its two first choices.
In particular, for any positive horizon with $ab\le1/2$, every deterministic schedule
strictly misses the fair-pair benchmark in at least one class.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.30, p. 468, poses retransmission after a failed packet.
Proved here: the two simultaneous balance conditions for this opposite-class cost benchmark.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_retry_polarity_obstruction (a b : ℝ) (prob : 0 < a ∧ a < b ∧ b < 1)
    (n : ℕ) (i j : ℕ → ℕ) (e : ℕ → Bool) (count : ∀ k < n, i k + j k = 2 * k) :
    let C := fun a b : ℝ => ∑ k∈range n,a^(i k)*b^(j k)*(1+if e k then a else b)
    let S := fun k : ℕ => (a*b)^k; let L := ∑ k∈range n,S k*(1+(a+b)/2)
    ((max (C a b) (C b a)≤L) ↔ (∀ k<n,i k=j k) ∧
      (∑ k∈range n,(if e k then S k else 0))=(∑ k∈range n,(if e k then 0 else S k))) ∧
      (0<n → a*b≤1/2 → L<max (C a b) (C b a)) := by
  classical
  intro C S L; have ap := prob.1; have ab := prob.2.1; have bp := ap.trans ab
  let G := fun m l : ℕ => a^m*b^l+b^m*a^l
  have floor k h m l (size : m+l=2*k+h) (small : h≤1) : G k (k+h)≤G m l ∧
      (h=0 → G m l=G k (k+h) → m=l) := by
    have sub (m l : ℕ) (le : m≤l) (sz : m+l=2*k+h) : G k (k+h)≤G m l ∧
        (h=0 → G m l=G k (k+h) → m=l) := by
      obtain ⟨d,dk⟩ := Nat.exists_eq_add_of_le (by omega : m≤k)
      have dl : l=m+d+d+h := by omega
      have eq : G m l-G k (k+h)=(a*b)^m*(b^d-a^d)*(b^(d+h)-a^(d+h)) := by
        rw [dk,dl]; dsimp only [G]; simp only [pow_add,mul_pow]; ring
      have p r := sub_nonneg.mpr (pow_le_pow_left₀ ap.le ab.le r)
      refine ⟨by linarith only [eq,
        mul_nonneg (mul_nonneg (pow_pos (mul_pos ap bp) m).le (p d)) (p (d+h))],?_⟩
      rintro rfl hit; by_contra! ne; have dn : d≠0 := by omega
      have g := sub_pos.mpr (pow_lt_pow_left₀ ab ap.le dn)
      have t := mul_pos (mul_pos (pow_pos (mul_pos ap bp) m) g) g
      simp only [Nat.add_zero] at eq hit; linarith only [t,eq,hit]
    rcases le_total m l with le|le
    · exact sub _ _ le size
    · have eq : G l m=G m l := by dsimp only [G]; ring
      have r := sub l m le (by omega); rw [eq] at r; exact ⟨r.1,fun x y => (r.2 x y).symm⟩
  let T := fun k => a^(i k)*b^(j k)*(1+if e k then a else b)+
    b^(i k)*a^(j k)*(1+if e k then b else a)
  have base k : G k k+G k (k+1)=2*(S k*(1+(a+b)/2)) := by
    dsimp only [G,S]; rw [mul_pow,pow_succ,pow_succ]; ring
  have bounds k (kn : k<n) : 2*(S k*(1+(a+b)/2))≤T k ∧
      (T k=2*(S k*(1+(a+b)/2)) → i k=j k) := by
    have even := floor k 0 (i k) (j k) (by simpa using count k kn) (by decide)
    simp only [Nat.add_zero] at even; rw [←base]; dsimp only [T]
    cases z : e k <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · have odd := (floor k 1 (i k) (j k+1) (by have h := count k kn; omega) (by decide)).1
      dsimp only [G] at odd even ⊢; simp only [pow_succ] at odd ⊢; constructor
      · linarith only [even.1,odd]
      · intro h; apply even.2 trivial; linarith only [even.1,h,odd]
    · have odd := (floor k 1 (i k+1) (j k) (by have h := count k kn; omega) (by decide)).1
      dsimp only [G] at odd even ⊢; simp only [pow_succ] at odd ⊢; constructor
      · linarith only [even.1,odd]
      · intro h; apply even.2 trivial; linarith only [even.1,h,odd]
  have tot : C a b+C b a=∑ k∈range n,T k := by dsimp only [C,T]; rw [sum_add_distrib]
  have form (balanced : ∀ k<n,i k=j k) : C a b-L=(a-b)/2*
      ((∑ k∈range n,if e k then S k else 0)-(∑ k∈range n,if e k then 0 else S k)) ∧
      C b a-L=(b-a)/2*
        ((∑ k∈range n,if e k then S k else 0)-(∑ k∈range n,if e k then 0 else S k)) := by
    constructor <;> dsimp only [C,L] <;> rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum] <;>
      apply sum_congr rfl <;> intro k hk <;> have h := balanced k (mem_range.mp hk) <;>
      have sz := count k (mem_range.mp hk) <;> have y : j k=k := by omega
    all_goals rw [h,y]; dsimp only [S]; rw [mul_pow]; split_ifs <;> ring
  have main : max (C a b) (C b a)≤L ↔ (∀ k<n,i k=j k) ∧
      (∑ k∈range n,(if e k then S k else 0))=(∑ k∈range n,(if e k then 0 else S k)) := by
    constructor
    · intro le; obtain ⟨al,bl⟩ := max_le_iff.mp le
      have full : (∑ k∈range n,T k)=∑ k∈range n,2*(S k*(1+(a+b)/2)) := by
        apply le_antisymm _ (sum_le_sum fun i hi => (bounds i (mem_range.mp hi)).1)
        rw [←tot,←mul_sum]; change _≤2*L; linarith only [al,bl]
      have all := (sum_eq_sum_iff_of_le (fun k hk => (bounds k (mem_range.mp hk)).1)).mp full.symm
      have h : ∀ k<n,i k=j k := fun k hk => (bounds k hk).2 (all k (mem_range.mpr hk)).symm
      obtain ⟨u,v⟩ := form h; refine ⟨h,?_⟩; apply sub_eq_zero.mp
      apply (mul_left_cancel₀ (sub_ne_zero.mpr ab.ne))
      rw [mul_zero]; linarith only [u,v,al,bl]
    · rintro ⟨h,eq⟩; obtain ⟨u,v⟩ := form h; rw [eq,sub_self,mul_zero] at u v
      exact max_le (le_of_eq (sub_eq_zero.mp u)) (le_of_eq (sub_eq_zero.mp v))
  refine ⟨main,?_⟩; intro nn small; by_contra! le; obtain ⟨_,eq⟩ := main.mp le
  have cap k : (∑ i∈range k,S i)<2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ']; change (∑ i∈range k,(a*b)^(i+1))+(a*b)^0<2
      simp only [pow_succ,←sum_mul,pow_zero]; change (∑ i∈range k,S i)*(a*b)+1<2
      nlinarith only [mul_lt_mul_of_pos_right ih (mul_pos ap bp),small]
  have tot : (∑ k∈range n,(if e k then S k else 0))+(∑ k∈range n,(if e k then 0 else S k))=
      ∑ k∈range n,S k := by
    rw [←sum_add_distrib]; apply sum_congr rfl; intro k _; split_ifs <;> simp
  have s0 : S 0=1 := pow_zero _
  cases h₀ : e 0
  · have low := single_le_sum (f:=fun k => if e k then 0 else S k)
      (fun k _ => by split_ifs <;> first | exact le_rfl | exact (pow_pos (mul_pos ap bp) k).le)
      (mem_range.mpr nn)
    simp only [h₀,Bool.false_eq_true,ite_false,s0] at low; linarith only [cap n,low,eq,tot]
  · have low := single_le_sum (f:=fun k => if e k then S k else 0)
      (fun k _ => by split_ifs <;> first | exact le_rfl | exact (pow_pos (mul_pos ap bp) k).le)
      (mem_range.mpr nn)
    simp only [h₀,ite_true,s0] at low; linarith only [cap n,low,eq,tot]

end InformationTheory
