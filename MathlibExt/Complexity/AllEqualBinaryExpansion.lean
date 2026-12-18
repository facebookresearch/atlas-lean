/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

private lemma uniqueCoeffs {n : ℕ} (c d : Finset (Fin n) → ZMod 2)
    (h : ∀ A : Finset (Fin n), A.powerset.sum c=A.powerset.sum d) : c=d := by
  classical
  funext A; induction A using Finset.strongInductionOn with
  | _ A ih =>
    have e := h A; have ha : A∈A.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ ha] at e
    have rest : ((A.powerset.erase A).sum c)=((A.powerset.erase A).sum d) := by
      apply sum_congr rfl; intro S hS; obtain ⟨ne,mem⟩ := mem_erase.mp hS
      exact ih S (ssubset_of_subset_of_ne (mem_powerset.mp mem) ne)
    rwa [rest,add_right_inj] at e

/-- **The polynomial over the two-element field of the equality function.**
Let $\mathrm{Equ}_n$ be the function on $n$ bits that is one exactly when all bits are equal.
Identify an assignment of $n$ bits with its set $A$ of true positions. The monomial indexed
by $S$ is one precisely on assignments containing $S$. For $n>0$, every proper subset has
coefficient one and the full-set coefficient vanishes in the unique multilinear expansion of
$\mathrm{Equ}_n$ over the field of two elements. The largest occurring degree is $n-1$. At
$n=0$ the only monomial is the empty one, which is also the full one; its coefficient is one,
so the test is always true.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.9, p. 164 (the computation asked for), with uniqueness from
Proposition 6.18, p. 149. The support, the degree $n-1$ and the case $n=0$ are derived here. -/
theorem all_equal_binary_expansion (n : ℕ) :
    let C := fun S : Finset (Fin n) => if n = 0 ∨ S ≠ univ then (1 : ZMod 2) else 0
    (∀ c : Finset (Fin n) → ZMod 2,
      (∀ A, (∑ S ∈ A.powerset, c S) = if A = ∅ ∨ A = univ then 1 else 0) ↔ c = C) ∧
      (0 < n → (∀ S, C S ≠ 0 → S.card ≤ n - 1) ∧ ∃ S, C S ≠ 0 ∧ S.card = n - 1) := by
  classical
  intro C
  have expand A : (∑ S ∈ A.powerset,C S)=if A=∅ ∨ A=univ then 1 else 0 := by
    rcases eq_or_ne n 0 with rfl|hn
    · have e : A=∅ := by ext x; exact x.elim0
      simp [C,e]
    by_cases e : A=∅
    · have h : (∅ : Finset (Fin n))≠univ := by
        intro z; have eq := congrArg card z
        simp only [card_empty,card_univ,Fintype.card_fin] at eq; exact hn eq.symm
      simp [e,C,hn,h]
    have fullsum : (∑ _S ∈ A.powerset,(1:ZMod 2))=0 := by
      rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow]; simp [show (2:ZMod 2)=0 by decide,e]
    by_cases full : A=univ
    · subst A; have mem : (univ : Finset (Fin n)) ∈ univ.powerset := mem_powerset.mpr Subset.rfl
      have t := sum_erase_add _ (fun _ : Finset (Fin n) => (1:ZMod 2)) mem
      rw [fullsum] at t
      rw [← sum_erase_add _ C mem]
      simp only [C,hn,false_or,ne_eq,not_true_eq_false,ite_false,add_zero]
      have eq : ∀ S ∈ ((univ : Finset (Fin n)).powerset.erase univ), S≠univ :=
        fun _ h => (mem_erase.mp h).1
      rw [sum_congr rfl (fun S h => ite_eq_left (eq S h))]; simp only [or_true,ite_true]
      linear_combination t - (by decide : (1:ZMod 2)+1=0)
    · have h S (hS : S∈A.powerset) : S≠univ := by
        rintro rfl; exact full (univ_subset_iff.mp (mem_powerset.mp hS))
      rw [show (∑ S ∈ A.powerset,C S)=∑ _S ∈ A.powerset,(1:ZMod 2) by
        apply sum_congr rfl; intro S hs; simp [C,h S hs]]
      simpa only [e,full,or_self,ite_false] using fullsum
  refine ⟨fun c => ⟨fun h => uniqueCoeffs c C fun A => (h A).trans (expand A).symm,
    fun h => h ▸ expand⟩,?_⟩
  intro hn; refine ⟨?_,?_⟩
  · intro S h; have ne : S≠univ := by rintro rfl; simp [C,hn.ne'] at h
    have t := card_lt_card (ssubset_of_subset_of_ne (subset_univ S) ne); simp at t; omega
  · let i : Fin n := ⟨0,hn⟩; refine ⟨univ.erase i,?_,by simp⟩
    have ne : univ.erase i≠univ := fun h => notMem_erase i univ (by rw [h]; exact mem_univ i)
    simp [C,ne]

end MathlibExt.Complexity
