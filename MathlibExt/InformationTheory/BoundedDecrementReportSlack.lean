/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Slack counts for limited-magnitude decrement errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan defines Hamming substitutions and
compares received neighborhoods. Here symbols are nonnegative integers, and both coordinatewise
and total decrement bounds matter; binary supports alone do not encode the channel.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BoundedDecrementReportSlack
open Finset

/-- **Common downward reports.** For each of two nonnegative integer words, require
that the receive value is no larger than the sent symbol and that their difference fits
both a per-coordinate cap and the parent's total budget. No modular wraparound is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan compares ordinary Hamming
neighborhoods. These observations charge each unit of downward displacement instead. -/
def legal {n : ℕ} (x y u v : Fin n → ℕ) (r s : ℕ) (z : Fin n → ℕ) :=
  (∀ i,z i ≤ x i ∧ z i ≤ y i ∧ x i-z i ≤ u i ∧ y i-z i ≤ v i) ∧
    (∑ i,(x i-z i)) ≤ r ∧ (∑ i,(y i-z i)) ≤ s

-- The proof's bijection sends a common report `z` to the slack vector `m - z`, with inverse
-- `d ↦ m - d`; the statement below only asserts that some bijection exists.
/-- **The coordinatewise minimum leaves only shared slack.** Let $x,y$ be words of $n$ natural
numbers with caps $u,v$ and budgets $r,s$, and call $z$ a common report when it is legal for both
(`legal`). Let $m_i=\min(x_i,y_i)$, $a_i=x_i-m_i$, $b_i=y_i-m_i$,
$c_i=\min(m_i,u_i-a_i,v_i-b_i)$ and $k=\min(r-\sum_i a_i,\,s-\sum_i b_i)$, all subtractions
truncated at zero. Then a common report exists if and only if $m$ is one; and if $m$ is a common
report, there is a bijection between the common reports and the vectors $d$ of natural numbers
with $d_i\le c_i$ for every $i$ and $\sum_i d_i\le k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. The source uses common observations to
discuss decoding. This finite integer-channel bijection distinguishes mandatory and optional
decrements. -/
theorem coordinates {n : ℕ} (x y u v : Fin n → ℕ) (r s : ℕ) :
    let m := fun i ↦ min (x i) (y i)
    let a := fun i ↦ x i-m i; let b := fun i ↦ y i-m i
    let c := fun i ↦ min (m i) (min (u i-a i) (v i-b i))
    let k := min (r-∑ i,a i) (s-∑ i,b i)
    ((∃ z,legal x y u v r s z) ↔ legal x y u v r s m) ∧
      (legal x y u v r s m → Nonempty ({z // legal x y u v r s z} ≃
        {d : Fin n → ℕ // (∀ i,d i ≤ c i) ∧ (∑ i,d i) ≤ k})) := by
  intro m a b c k
  have prop (z) (hz : legal x y u v r s z) : ∀ i,z i ≤ m i := fun i ↦ le_min (hz.1 i).1 (hz.1 i).2.1
  have mx i : m i ≤ x i := min_le_left ..
  have my i : m i ≤ y i := min_le_right ..
  constructor
  · constructor
    · rintro ⟨z,h⟩; have le := prop z h
      refine ⟨fun i ↦ ⟨mx i,my i,?_,?_⟩,?_,?_⟩
      · exact (Nat.sub_le_sub_left (le i) _).trans (h.1 i).2.2.1
      · exact (Nat.sub_le_sub_left (le i) _).trans (h.1 i).2.2.2
      · exact (sum_le_sum fun i _ ↦ Nat.sub_le_sub_left (le i) _).trans h.2.1
      · exact (sum_le_sum fun i _ ↦ Nat.sub_le_sub_left (le i) _).trans h.2.2
    · exact fun h ↦ ⟨m,h⟩
  · intro base
    let up := fun (d : Fin n → ℕ) i ↦ m i-d i
    let down := fun (z : Fin n → ℕ) i ↦ m i-z i
    have eq (z : Fin n → ℕ) (le : ∀ i,z i ≤ m i) i :
        x i-z i=a i+down z i ∧ y i-z i=b i+down z i := by
      dsimp [a,b,down]; have := le i; have := mx i; have := my i; omega
    refine ⟨{ toFun := fun z ↦ ⟨down z.val,?_⟩
              invFun := fun d ↦ ⟨up d.val,?_⟩
              left_inv := fun z ↦ ?_
              right_inv := fun d ↦ ?_ }⟩
    · have h := z.property; have e := eq z.val (prop _ h)
      constructor
      · intro i; dsimp [c]; refine le_min (Nat.sub_le ..) (le_min ?_ ?_) <;>
          have hh := (h.1 i).2.2 <;> have h₁ := (e i).1 <;> have h₂ := (e i).2 <;> omega
      · have h₁ := h.2.1; have h₂ := h.2.2; simp_rw [fun i ↦ (e i).1,sum_add_distrib] at h₁
        simp_rw [fun i ↦ (e i).2,sum_add_distrib] at h₂; dsimp [k]; omega
    · have h := d.property; have le i : d.val i ≤ m i := (h.1 i).trans (min_le_left ..)
      have e := eq (up d.val) (fun i ↦ Nat.sub_le ..)
      have id i : down (up d.val) i=d.val i := Nat.sub_sub_self (le i)
      refine ⟨fun i ↦ ⟨(Nat.sub_le ..).trans (mx i),(Nat.sub_le ..).trans (my i),?_,?_⟩,?_,?_⟩
      · rw [(e i).1,id]; have h := (h.1 i).trans (min_le_right ..); have z := (base.1 i).2.2.1
        dsimp [a] at *; omega
      · rw [(e i).2,id]; have h := (h.1 i).trans (min_le_right ..); have z := (base.1 i).2.2.2
        dsimp [b] at *; omega
      · simp_rw [fun i ↦ (e i).1,id,sum_add_distrib]
        have le := h.2.trans (min_le_left ..); have := base.2.1
        change (∑ i,a i) ≤ r at this; omega
      · simp_rw [fun i ↦ (e i).2,id,sum_add_distrib]
        have le := h.2.trans (min_le_right ..); have := base.2.2
        change (∑ i,b i) ≤ s at this; omega
    · apply Subtype.ext; funext i; exact Nat.sub_sub_self (prop _ z.property i)
    · apply Subtype.ext; funext i; exact Nat.sub_sub_self ((d.property.1 i).trans (min_le_left ..))

/-- **Enumerate slack allocations at a finite budget.** For a list of capacities and a budget
$k$: the empty list gives $1$, and a list $h::hs$ gives
$\sum_{d=0}^{\min(h,k)}$ `allocations hs (k - d)`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134, on Hamming balls and list decoding, as
context only. The recursion for bounded slack allocations is derived here. -/
def allocations : List ℕ → ℕ → ℕ
  | [],_ => 1
  | h::hs,k => ∑ d ∈ range (min h k+1),allocations hs (k-d)

/-- **The slack recurrence counts distinct bounded vectors.** Let $M$ be a natural number,
$c_0,\dots,c_{n-1}$ capacities with $c_i\le M$, and $k$ a budget. The number of functions $x$
from $\{0,\dots,n-1\}$ to $\{0,\dots,M\}$ with $x_i\le c_i$ for every $i$ and
$\sum_i x_i\le k$ equals `allocations [c_0, ..., c_{n-1}] k`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134, on Hamming balls and list decoding, as
context only. This count of slack vectors under individual caps and a total budget is derived
here. -/
theorem enumerate {n : ℕ} (M : ℕ) (c : Fin n → ℕ) (hc : ∀ i, c i ≤ M) (k : ℕ) :
    #{x : Fin n → Fin (M + 1) | (∀ i,(x i).val ≤ c i) ∧ (∑ i,(x i).val) ≤ k}=
      allocations (List.ofFn c) k := by
  classical
  induction n generalizing k with
  | zero => simp [allocations]
  | succ n ih =>
    let tail := fun i : Fin n ↦ c i.succ
    rw [List.ofFn_succ,allocations,card_filter,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Fin (M + 1))),
      Fintype.sum_prod_type]
    let T := (univ : Finset (Fin (M + 1))).filter (fun a ↦ a.val ≤ min (c 0) k)
    have row (a : Fin (M + 1)) : (∑ v : Fin n → Fin (M + 1), if
        (∀ i,(Fin.cons (α := fun _ : Fin (n+1) ↦ Fin (M + 1)) a v i).val ≤ c i) ∧
          (∑ i,(Fin.cons (α := fun _ : Fin (n+1) ↦ Fin (M + 1)) a v i).val) ≤ k then 1 else 0)=
        if a ∈ T then allocations (List.ofFn tail) (k-a.val) else 0 := by
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.sum_univ_succ]
      by_cases h : a ∈ T
      · rw [ite_eq_left h,← ih tail (fun i ↦ hc i.succ),card_filter]; apply sum_congr rfl
        intro v _; have z := (mem_filter.mp h).2
        have ac := z.trans (min_le_left ..); have ak := z.trans (min_le_right ..)
        dsimp [tail]; by_cases tailCap : ∀ i,(v i).val ≤ c i.succ
        · simp only [ac,tailCap,implies_true,true_and]; split_ifs <;> omega
        · simp only [tailCap,and_false,false_and,ite_false]
      · rw [ite_eq_right h]; apply sum_eq_zero; intro v _; apply ite_eq_right; rintro ⟨⟨h₁,_⟩,h₂⟩
        exact h (mem_filter.mpr ⟨mem_univ _,le_min h₁ (by omega)⟩)
    change (∑ a : Fin (M + 1),∑ v : Fin n → Fin (M + 1), if
        (∀ i,(Fin.cons (α := fun _ : Fin (n+1) ↦ Fin (M + 1)) a v i).val ≤ c i) ∧
          (∑ i,(Fin.cons (α := fun _ : Fin (n+1) ↦ Fin (M + 1)) a v i).val) ≤ k then 1 else 0)=_
    simp_rw [row,← sum_filter]; rw [filter_mem_eq_inter,univ_inter]
    apply sum_bij (fun a _ ↦ a.val)
    · intro a ha; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
    · intro a _ b _ e; exact Fin.ext e
    · intro d hd; have le := mem_range.mp hd; have h := hc 0
      exact ⟨⟨d,by omega⟩,mem_filter.mpr ⟨mem_univ _,show d ≤ min (c 0) k by omega⟩,rfl⟩
    · intros; rfl

end MathlibExt.InformationTheory.BoundedDecrementReportSlack
