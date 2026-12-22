/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **A missing adjacent log odds ratio is strictly ordered by the corresponding corner mass.**
Compare positive tables with at least three rows and columns and identical margins. All their
adjacent-square log odds agree except possibly at $(r,s)$. The symmetrized relative
entropy equals the change in that square's log odds times the change of mass strictly
above both indices. The product is positive for distinct tables. Thus an observed
corner mass can replace that missing local odds ratio without ambiguity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite positive probability spaces
and their products. The recovery of a positive joint table with a missing local odds ratio is
proved here. -/
theorem missing_plaquette_corner (N M : ℕ) (row : Fin (N + 2)) (col : Fin (M + 2))
    (p q : ℕ → ℕ → ℝ) (pp : ∀ i ≤ N + 2, ∀ j ≤ M + 2, 0 < p i j)
    (pq : ∀ i ≤ N + 2, ∀ j ≤ M + 2, 0 < q i j) :
    let n := N+2; let m := M+2
    let r := row.val; let s := col.val
    let R := range (n+1); let C := range (m+1)
    let odds := fun (p : ℕ → ℕ → ℝ) i j => log (p (i+1) (j+1))+log (p i j)-
      log (p (i+1) j)-log (p i (j+1))
    let corner := fun (p : ℕ → ℕ → ℝ) => ∑ i∈R,∑ j∈C,if r < i ∧ s < j then p i j else 0
    let gap := odds q r s-odds p r s
    (∀ i≤n,(∑ j∈C,p i j)=∑ j∈C,q i j) → (∀ j≤m,(∑ i∈R,p i j)=∑ i∈R,q i j) →
      (∀ i < n,∀ j < m,i≠r ∨ j≠s → odds p i j=odds q i j) →
      (∑ i∈R,∑ j∈C,(q i j-p i j)*(log (q i j)-log (p i j)))=gap*(corner q-corner p) ∧
        (¬(∀ i≤n,∀ j≤m,p i j=q i j) → 0<gap*(corner q-corner p)) := by
  intro n m r s R C odds corner gap rows cols localEq
  let d := fun i j => log (q i j)-log (p i j)
  let h := fun i j => q i j-p i j
  let step := fun (r i : ℕ) => if r < i then (1:ℝ) else 0
  have jump (a i : ℕ) : step a (i+1)-step a i=(if a=i then 1 else 0) := by
    dsimp only [step]; split_ifs <;> first | omega | norm_num
  let f := fun i j => d i j-gap*step r i*step s j
  have mix i (hi : i < n) j (hj : j < m) : f (i+1) (j+1)-f i (j+1)=f (i+1) j-f i j := by
    have v : d (i+1) (j+1)-d i (j+1)-(d (i+1) j-d i j)=odds q i j-odds p i j := by
      dsimp only [d,odds]; ring
    have e : odds q i j-odds p i j=gap*(step r (i+1)-step r i)*(step s (j+1)-step s j) := by
      rw [jump,jump]; by_cases a : i=r <;> by_cases b : j=s
      · subst i; subst j; simp [gap]
      · rw [←localEq _ hi _ hj (Or.inr b)]; simp [Ne.symm b]
      · rw [←localEq _ hi _ hj (Or.inl a)]; simp [Ne.symm a]
      · rw [←localEq _ hi _ hj (Or.inl a)]; simp [Ne.symm a]
    dsimp only [f]; linear_combination v+e
  have strip i (hi : i < n) j (hj : j≤m) : f (i+1) j-f i j=f (i+1) 0-f i 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (mix i hi j (by omega)).trans (ih (by omega))
  have sep i (hi : i≤n) j (hj : j≤m) : f i j=f i 0+(f 0 j-f 0 0) := by
    induction i with
    | zero => ring
    | succ i ih => linarith only [strip i (by omega) j hj,ih (by omega)]
  have one i (hi : i∈R) j (hj : j∈C) : h i j*d i j=
      h i j*f i 0+h i j*(f 0 j-f 0 0)+gap*(if r < i ∧ s < j then h i j else 0) := by
    have z := sep i (mem_range.mp hi |> Nat.le_of_lt_succ) j (mem_range.mp hj |> Nat.le_of_lt_succ)
    change d i j-gap*step r i*step s j=_ at z
    have chip : (if r < i ∧ s < j then h i j else 0)=h i j*(step r i*step s j) := by
      by_cases a : r < i <;> by_cases b : s < j <;> simp [step,a,b]
    rw [chip]; linear_combination h i j*z
  have row0 i (hi : i∈R) : ∑ j∈C,h i j=0 := by
    dsimp only [h]; rw [sum_sub_distrib,rows i (by simpa [R] using hi),sub_self]
  have col0 j (hj : j∈C) : ∑ i∈R,h i j=0 := by
    dsimp only [h]; rw [sum_sub_distrib,cols j (by simpa [C] using hj),sub_self]
  have eq : (∑ i∈R,∑ j∈C,h i j*d i j)=gap*(corner q-corner p) := by
    have u : (∑ i∈R,∑ j∈C,h i j*f i 0)=0 := by
      apply sum_eq_zero; intro i hi; rw [←sum_mul,row0 i hi,zero_mul]
    have v : (∑ i∈R,∑ j∈C,h i j*(f 0 j-f 0 0))=0 := by
      rw [sum_comm]; apply sum_eq_zero; intro j hj; rw [←sum_mul,col0 j hj,zero_mul]
    dsimp only [corner]; rw [mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    calc
      _ = ∑ i∈R,∑ j∈C,(h i j*f i 0+h i j*(f 0 j-f 0 0)+
          gap*(if r < i ∧ s < j then h i j else 0)) :=
        sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => one i hi j hj))
      _ = _ := by
        simp only [sum_add_distrib,u,v,zero_add]; apply sum_congr rfl; intro i _
        rw [mul_sum,mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro j _
        dsimp only [h]; split_ifs <;> ring
  refine ⟨eq,fun ne => ?_⟩; rw [←eq]; push Not at ne; obtain ⟨i,hi,j,hj,nz⟩ := ne
  have strict u (hu : u≤n) v (hv : v≤m) (e : p u v≠q u v) : 0<h u v*d u v := by
    dsimp only [h,d]; rcases lt_or_gt_of_ne e with l|l
    · exact mul_pos (sub_pos.mpr l) (sub_pos.mpr (log_lt_log (pp _ hu _ hv) l))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr l) (sub_neg.mpr (log_lt_log (pq _ hu _ hv) l))
  have nn u (hu : u∈R) v (hv : v∈C) : 0≤h u v*d u v := by
    by_cases e : p u v=q u v; · simp [h,e]
    exact (strict _ (Nat.le_of_lt_succ (mem_range.mp hu))
      _ (Nat.le_of_lt_succ (mem_range.mp hv)) e).le
  apply sum_pos' (fun u hu => sum_nonneg (nn u hu)); refine ⟨i,mem_range.mpr (by omega),?_⟩
  exact sum_pos' (nn i (mem_range.mpr (by omega))) ⟨j,mem_range.mpr (by omega),strict _ hi _ hj nz⟩

end MathlibExt.Probability
