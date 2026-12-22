/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# Word identification with a fixed reference histogram

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming comparisons of words, pp. 132–134. Vadhan measures disagreement between indexed
words. The restricted family of permuted probes and the complete ambiguity criterion are proved
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PermutedReferenceAgreementFibers
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq A]

/-- **Agreement with a permuted reference.** Count matching sites, using integer
counts so that differences of two query responses may have either sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming comparisons of words, pp. 132–134. Vadhan measures disagreement at word
coordinates. This fixed-composition query is defined here. -/
def hits (x r : I → A) (σ : Equiv.Perm I) : ℤ := ∑ i,if x i=r (σ i) then 1 else 0

/-- **A full reference histogram separates all nonconstant words.** Query agreement
for every permutation of a reference word containing every alphabet letter. Two hidden words
produce exactly the same answers if and only if they agree, or they are both constant and
their respective letters have equal reference counts. Reference counts need not be distinct;
no positionwise query with a different histogram is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming comparisons of words, pp. 132–134. Vadhan measures relative Hamming distance,
the fraction of differing coordinates. This classification for a prescribed histogram of probes
is proved here. -/
theorem identify (r x y : I → A) (all : Function.Surjective r) :
    (∀ σ,hits x r σ=hits y r σ) ↔ x=y ∨ ∃ a b : A,
      (∀ i,x i=a) ∧ (∀ i,y i=b) ∧ (∑ i,if r i=a then (1:ℤ) else 0)=∑ i,if r i=b then 1 else 0 := by
  classical
  let bit := fun a b : A ↦ if a=b then (1:ℤ) else 0
  let d := fun i a ↦ bit (x i) a-bit (y i) a
  have const (w : I → A) a (h : ∀ i,w i=a) σ : hits w r σ=∑ i,if r i=a then 1 else 0 := by
    dsimp [hits]; simp_rw [h]
    simpa only [eq_comm] using Equiv.sum_comp σ (fun i ↦ if r i=a then (1:ℤ) else 0)
  constructor
  · intro same; by_cases e : x=y; · exact Or.inl e
    obtain ⟨i,ne⟩ : ∃ i,x i≠y i := by by_contra! h; exact e (funext h)
    let a := x i; let b := y i
    have pin (j : I) (ij : i≠j) : d j a-d j b=2 := by
      obtain ⟨u,hu⟩ := all a; obtain ⟨v,hv⟩ := all b
      have uv : u≠v := by rintro rfl; exact ne (hu.symm.trans hv)
      let τ := Equiv.swap i u; let η := τ.trans (Equiv.swap (τ j) v)
      have ti : τ i=u := Equiv.swap_apply_left ..
      have ji : τ j≠u := fun eq ↦ ij (τ.injective (ti.trans eq.symm))
      have ea : r (η i)=a := by
        dsimp only [η]; rw [Equiv.trans_apply,ti,Equiv.swap_apply_of_ne_of_ne ji.symm uv,hu]
      have eb : r (η j)=b := by dsimp only [η]; rw [Equiv.trans_apply,Equiv.swap_apply_left,hv]
      let η' := (Equiv.swap i j).trans η
      have zero (σ : Equiv.Perm I) : (∑ k,d k (r (σ k)))=0 := by
        change (∑ k,(bit (x k) (r (σ k))-bit (y k) (r (σ k))))=0
        rw [sum_sub_distrib]; exact sub_eq_zero.mpr (same σ)
      have cell k : d k (r (η k))-d k (r (η' k))=
          (if k=i then d i a-d i b else 0)+(if k=j then d j b-d j a else 0) := by
        dsimp only [η',Equiv.trans_apply]; by_cases ki : k=i
        · subst k; simp [ea,eb,ij]
        · by_cases kj : k=j
          · subst k; simp [ea,eb,ij.symm]
          · simp [ki,kj,Equiv.swap_apply_of_ne_of_ne ki kj]
      have s := sum_congr (s₁ := univ) rfl (fun k _ ↦ cell k)
      simp only [sum_sub_distrib,sum_add_distrib,zero,sub_self,sum_ite_eq',mem_univ,ite_true] at s
      have di : d i a-d i b=2 := by simp [d,bit,a,b,ne,ne.symm]
      linarith only [s,di]
    have pair j : x j=a ∧ y j=b := by
      by_cases eq : i=j; · subst j; exact ⟨rfl,rfl⟩
      have h := pin j eq; dsimp [d,bit] at h; split_ifs at h <;> first | omega | tauto
    have xa := fun j ↦ (pair j).1; have yb := fun j ↦ (pair j).2
    exact Or.inr ⟨a,b,xa,yb,(const x a xa 1).symm.trans ((same 1).trans (const y b yb 1))⟩
  · rintro (rfl|⟨a,b,xa,yb,m⟩) σ
    · rfl
    · rw [const _ _ xa,const _ _ yb,m]

end MathlibExt.InformationTheory.PermutedReferenceAgreementFibers
