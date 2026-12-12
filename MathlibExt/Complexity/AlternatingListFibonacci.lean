/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Sharp simultaneous integer weights for an alternating priority list.**
There are $n$ pairs of bits, each with a positive and a negative entry. Higher indices
have priority; within a pair the negative entry wins. Empty input rejects. Write the
integer score as an offset plus the sum of active positive weights $A_j$ minus the
sum of active negative weights $B_j$, and accept exactly for positive score. Every
representation has $A_j\ge F_{2j+1}$ and $B_j\ge F_{2j+2}$ at each zero-based index.
The zero offset and these Fibonacci weights attain all bounds simultaneously; no sign
assumptions on a competing representation are needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.23, p. 87, asks for a linear threshold representation of
decision lists. The simultaneous sharp coefficient lower bounds for the alternating list are
proved here. -/
theorem alternating_list_fibonacci (n : ℕ) :
    let ok := fun (c : ℤ) (A B : ℕ → ℤ) =>
      ∀ (X : Finset ℕ), X ⊆ range n → ∀ (Y : Finset ℕ), Y ⊆ range n →
      (0 < c + (∑ j ∈ X, A j) - (∑ j ∈ Y, B j) ↔ ∃ i ∈ X, ∀ j ∈ Y, j < i)
    let U := fun j => (Nat.fib (2*j+1):ℤ)
    let V := fun j => (Nat.fib (2*j+2):ℤ)
    ok 0 U V ∧ ∀ c A B,ok c A B → c≤0 ∧ ∀ j<n,U j≤A j ∧ V j≤B j := by
  classical
  intro ok U V
  have ur j : U (j+1)=U j+V j := by
    dsimp only [U,V]; rw [show 2*(j+1)+1=(2*j+1)+2 by omega,Nat.fib_add_two]; push_cast; rfl
  have vr j : V (j+1)=V j+U (j+1) := by
    dsimp only [U,V]; rw [show 2*(j+1)+2=(2*j+2)+2 by omega,Nat.fib_add_two]; push_cast; rfl
  have us j : (∑ t∈range j,V t)=U j-1 := by
    induction j with
    | zero => simp [U]
    | succ j ih => rw [sum_range_succ,ih,ur]; ring
  have vs j : (∑ t∈range (j+1),U t)=V j := by
    induction j with
    | zero => norm_num [U,V,Nat.fib_add_two]
    | succ j ih => rw [sum_range_succ,ih,vr]
  have up j : 0≤U j := Int.natCast_nonneg _
  have vp j : 0≤V j := Int.natCast_nonneg _
  constructor
  · intro X _ Y _; constructor
    · intro pos; by_contra! none
      by_cases empty : Y=∅
      · subst Y; have noX : X=∅ := eq_empty_iff_forall_notMem.mpr fun i h => by simpa using none i h
        simp [noX] at pos
      · let j := Y.max' (nonempty_iff_ne_empty.mpr empty)
        have inc : X⊆range (j+1) := by
          intro i hi; obtain ⟨t,ht,le⟩ := none i hi; exact mem_range.mpr (by
            have bound : t≤j := le_max' _ _ ht; omega)
        have gain := sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => up i)
        have loss := single_le_sum (f := V) (fun i _ => vp i)
          (max'_mem Y (nonempty_iff_ne_empty.mpr empty))
        rw [vs] at gain; change V j≤_ at loss; linarith
    · rintro ⟨i,hi,dom⟩; have l := single_le_sum (f := U) (fun j _ => up j) hi
      have sub : Y⊆range i := fun j hj => mem_range.mpr (dom j hj)
      have v := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => vp j); rw [us] at v; omega
  · intro c A B rep
    have c0 : c≤0 := by simpa using (rep ∅ (empty_subset _) ∅ (empty_subset _))
    have plus j (hj : j<n) : 1+(∑ t∈range j,B t)-c≤A j := by
      have e := (rep {j} (singleton_subset_iff.mpr (mem_range.mpr hj)) (range j)
        (range_mono hj.le)).mpr ⟨j,mem_singleton_self _,fun t ht => mem_range.mp ht⟩
      simp only [sum_singleton] at e; omega
    have minus j (hj : j<n) : c+(∑ t∈range (j+1),A t)≤B j := by
      have e := rep (range (j+1)) (range_mono hj) {j} (singleton_subset_iff.mpr (mem_range.mpr hj))
      have neg : ¬∃ i ∈ range (j+1), ∀ t ∈ ({j} : Finset ℕ), t < i := by
        rintro ⟨i,hi,h⟩; have := h j (mem_singleton_self _); have := mem_range.mp hi; omega
      have z := mt e.mp neg; simp only [sum_singleton] at z; omega
    refine ⟨c0,?_⟩
    have cum j (hj : j<n) : U j≤1+∑ t∈range j,B t ∧ V j≤c+∑ t∈range (j+1),A t := by
      induction j with
      | zero => have z := plus 0 hj; norm_num [U,V,Nat.fib_add_two] at z ⊢; omega
      | succ j ih =>
        obtain ⟨x,y⟩ := ih (by omega); have neg := minus j (by omega)
        have q : U (j+1)≤1+∑ t∈range (j+1),B t := by rw [ur,sum_range_succ]; omega
        refine ⟨q,?_⟩; rw [vr,sum_range_succ]; have p := plus (j+1) hj; omega
    intro j hj; obtain ⟨x,y⟩ := cum j hj; exact ⟨by have := plus j hj; omega,y.trans (minus j hj)⟩

end BooleanCube
