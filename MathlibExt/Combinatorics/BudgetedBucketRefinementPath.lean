/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Collision gains along budgeted bucket refinements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary collisions, pp. 66–67; Problem 3.6, second frequency moment, pp. 75–76. Vadhan
discusses dictionary collisions and the second frequency moment. The fixed tag budget, nested
optimum and load information in its marginal gains are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BudgetedBucketRefinementPath
open Finset
variable {B : Type*} [Fintype B]

/-- **One more tagged resident.** In a bucket of load $L$, moving resident number
$j+1$ to the tagged side gains $L-1-2j$ separated unordered pairs. Gains can be negative
near the end of a fixed-budget refinement, so the arithmetic is signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary collisions, pp. 66–67; Problem 3.6, second frequency moment, pp. 75–76. Vadhan
counts dictionary collisions. The marginal effect of a binary tag is defined here. -/
def gain (L j : ℕ) : ℤ := (L:ℤ)-1-2*(j:ℤ)

/-- **A sorted gain path is optimal at every tag budget.** Index all resident slots
in nonincreasing order of their gains, listing every slot once. Each initial segment is a
valid prefix of resident slots within each bucket, since gains fall strictly there. It
therefore maximizes the number of separated pairs among all tag allocations of that size.
Across the full path, the frequency of gain $k$ minus that of gain $k+2$ counts exactly
buckets of size $k+1$ for nonnegative $k$. Thus the curve retains the full positive load
inventory. The sorting permutation is supplied; no running time is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary collisions, pp. 66–67; Problem 3.6, second frequency moment, pp. 75–76. Vadhan
studies bucket collisions and frequency moments. The budgeted tag optimum and inversion of its
gain spectrum are proved here. -/
theorem path (L : B → ℕ) (n : ℕ) (ord : Fin n ≃ (i : B) × Fin (L i))
    (sorted : Antitone fun j ↦ gain (L (ord j).1) (ord j).2.val) :
    let g := fun j ↦ gain (L (ord j).1) (ord j).2.val
    let take := fun t (i : B) ↦ (univ.filter (fun j : Fin (L i) ↦ (ord.symm ⟨i,j⟩).val<t)).card
    let score := fun a : B → ℕ ↦ ∑ i,(a i:ℤ)*((L i:ℤ)-a i)
    (∀ t≤n,(∀ i,take t i≤L i) ∧ (∑ i,take t i)=t ∧
      score (take t)=(∑ j : Fin n,if j.val<t then g j else 0) ∧
      ∀ a,(∀ i,a i≤L i) → (∑ i,a i)=t → score a≤score (take t)) ∧
      ∀ k : ℕ,(univ.filter (fun j ↦ g j=k)).card=
        (univ.filter (fun j ↦ g j=(k:ℤ)+2)).card+(univ.filter (fun i ↦ L i=k+1)).card := by
  classical
  intro g take score
  have cutCount {m z : ℕ} (hz : z≤m) : (univ.filter (fun j : Fin m ↦ j.val<z)).card=z := by
    let e : ↥(univ.filter (fun j : Fin m ↦ j.val<z)) ≃ Fin z :=
      { toFun := fun j ↦ ⟨j.val.val,(mem_filter.mp j.property).2⟩
        invFun := fun j ↦ ⟨⟨j.val,j.isLt.trans_le hz⟩,by simp [j.isLt]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e
  let menu := fun (a : B → ℕ) ↦ univ.filter (fun j : Fin n ↦ (ord j).2.val<a (ord j).1)
  have card a (ok : ∀ i,a i≤L i) : (menu a).card=∑ i,a i := by
    have tr := Equiv.sum_comp ord (fun t ↦ if t.2.val<a t.1 then 1 else (0:ℕ))
    rw [Fintype.sum_sigma] at tr; simpa [menu,← sum_filter,cutCount (ok _)] using tr
  have profit a (ok : ∀ i,a i≤L i) : score a=∑ j ∈ menu a,g j := by
    have cell i : (∑ j : Fin (L i),if j.val<a i then gain (L i) j.val else 0)=
        (a i:ℤ)*((L i:ℤ)-a i) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j<a i then gain (L i) j else 0),← sum_filter]
      have eq : (range (L i)).filter (fun j ↦ j<a i)=range (a i) := by
        ext j; have limit := ok i; simp; omega
      rw [eq]; have tel := sum_range_sub (fun j : ℕ ↦ (j:ℤ)*((L i:ℤ)-j)) (a i)
      simpa only [Nat.cast_zero,zero_mul,sub_zero] using
        (show (∑ j ∈ range (a i),gain (L i) j)=_ from
        sum_congr rfl (fun j _ ↦ by dsimp [gain]; ring)) |>.trans tel
    have tr := Equiv.sum_comp ord (fun t ↦ if t.2.val<a t.1 then gain (L t.1) t.2.val else (0:ℤ))
    rw [Fintype.sum_sigma] at tr; simpa [score,menu,g,sum_filter,cell] using tr.symm
  have cap t i : take t i≤L i := by
    simpa [take] using card_le_univ (univ.filter (fun j : Fin (L i) ↦ (ord.symm ⟨i,j⟩).val<t))
  have order t i (j : Fin (L i)) : j.val<take t i ↔ (ord.symm ⟨i,j⟩).val<t := by
    let S := univ.filter (fun j : Fin (L i) ↦ (ord.symm ⟨i,j⟩).val<t)
    have down {v w : Fin (L i)} (lt : v<w) : ord.symm ⟨i,v⟩<ord.symm ⟨i,w⟩ := by
      by_contra! le
      have h := sorted le
      change gain (L (ord (ord.symm ⟨i,v⟩)).1) (ord (ord.symm ⟨i,v⟩)).2.val ≤
        gain (L (ord (ord.symm ⟨i,w⟩)).1) (ord (ord.symm ⟨i,w⟩)).2.val at h
      rw [ord.apply_symm_apply,ord.apply_symm_apply] at h; dsimp [gain] at h; omega
    constructor
    · intro small; by_contra! outside
      have sub : S ⊆ univ.filter (fun z ↦ z.val<j.val) := by
        intro z hz; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; have h := (mem_filter.mp hz).2
        by_contra! le; rcases eq_or_lt_of_le (show j≤z from le) with rfl|lt; · omega
        have r := down lt; omega
      have h := card_le_card sub; rw [cutCount j.isLt.le] at h; change j.val<S.card at small; omega
    · intro inc; have sub : univ.filter (fun z : Fin (L i) ↦ z.val<j.val+1) ⊆ S := by
        intro z hz; have le := (mem_filter.mp hz).2; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        rcases eq_or_lt_of_le (show z≤j by change z.val≤j.val; omega) with rfl|lt; · exact inc
        have h := down lt; omega
      have ct := card_le_card sub; rw [cutCount j.isLt] at ct; exact ct
  have menuTake t : menu (take t)=univ.filter (fun j : Fin n ↦ j.val<t) := by
    ext j; simp only [menu,mem_filter,mem_univ,true_and,order]
    change (ord.symm (ord j)).val<t ↔ _; rw [ord.symm_apply_apply]
  constructor
  · intro t ht; have m := menuTake t; have cnt := card (take t) (cap t); rw [m,cutCount ht] at cnt
    have best := profit (take t) (cap t); rw [m] at best
    refine ⟨cap t,cnt.symm,by simpa [sum_filter] using best,?_⟩
    intro a ok sum; rw [profit a ok,best]; let S := menu a
    let T := univ.filter (fun j : Fin n ↦ j.val<t)
    change (∑ j ∈ S,g j)≤∑ j ∈ T,g j
    have equal : S.card=T.card := (card a ok).trans (sum.trans (cutCount ht).symm)
    have diff : (S \ T).card=(T \ S).card := by
      have l := card_sdiff_add_card_inter S T; have r := card_sdiff_add_card_inter T S
      rw [inter_comm T S] at r; omega
    by_cases endp : t=n
    · have full : T=univ := by ext j; simp [T,endp];
      have same : S=T := eq_of_subset_of_card_le (full ▸ subset_univ _) equal.ge; rw [same]
    · let mid : Fin n := ⟨t,by omega⟩
      have l : (∑ j ∈ S \ T,g j)≤∑ _j ∈ S \ T,g mid := sum_le_sum fun j hj ↦
        sorted (show mid≤j by change t≤j.val; simpa [T] using (mem_sdiff.mp hj).2)
      have r : (∑ _j ∈ T \ S,g mid)≤∑ j ∈ T \ S,g j := sum_le_sum fun j hj ↦
        sorted (show j≤mid from (mem_filter.mp (mem_sdiff.mp hj).1).2.le)
      have ls := sum_sdiff (inter_subset_left (s₁ := S) (s₂ := T)) (f := g)
      have rs := sum_sdiff (inter_subset_right (s₁ := S) (s₂ := T)) (f := g)
      have sa : S \ (S ∩ T)=S \ T := by ext; simp
      have ta : T \ (S ∩ T)=T \ S := by ext; simp
      rw [sa] at ls; rw [ta] at rs; rw [sum_const,diff] at l; rw [sum_const] at r; linarith
  · intro k
    have tr (v : ℤ) := Equiv.sum_comp ord (fun t ↦ if gain (L t.1) t.2.val=v then 1 else (0:ℕ))
    have cell (n : ℕ) : (∑ j ∈ range n,if gain n j=k then 1 else (0:ℕ))=
        (∑ j ∈ range n,if gain n j=(k:ℤ)+2 then 1 else 0)+(if n=k+1 then 1 else 0) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [sum_range_succ',sum_range_succ (f := fun j ↦ if gain (n+1) j=(k:ℤ)+2 then 1 else (0:ℕ))]
        have shift j : gain (n+1) (j+1)=k ↔ gain (n+1) j=(k:ℤ)+2 := by dsimp [gain]; omega
        have last : gain (n+1) n≠(k:ℤ)+2 := by dsimp [gain]; omega
        have first : gain (n+1) 0=k ↔ n+1=k+1 := by dsimp [gain]; omega
        simp only [shift,last,first,ite_false,add_zero]
    have counts (v : ℤ) : (∑ j : Fin n,if g j=v then 1 else (0:ℕ))=
        ∑ i,∑ j ∈ range (L i),if gain (L i) j=v then 1 else 0 := by
      rw [tr v,Fintype.sum_sigma]; apply sum_congr rfl; intro i _
      exact Fin.sum_univ_eq_sum_range (fun j ↦ if gain (L i) j=v then 1 else 0) _
    have h := sum_congr (s₁ := univ) rfl (fun i _ ↦ cell (L i)); rw [sum_add_distrib] at h
    rw [← counts,← counts] at h; simpa [g] using h

end MathlibExt.Combinatorics.BudgetedBucketRefinementPath
