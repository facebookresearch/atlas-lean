/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Blind self-pairs in a reinforced matching table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan uses hash addresses for lookup. The reinforced permutation and separately
attenuated address banks are introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.OffdiagonalBoostedAddressMatching
open Finset

/-- **Log reading of a private row and column with one reinforced partner.**
On a finite address set, row and column log gains add. At the row's partner
under a permutation another log gain is added. Positive extra gains correspond
to multiplicative boosts strictly above one. The diagonal need never be read.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan uses hash addresses as lookup keys. Here two detectors have private gains
and a hidden matching selects the reinforced address in each row. -/
noncomputable def reading {I : Type*} [DecidableEq I] (s : Equiv.Perm I)
    (r c u : I → ℝ) (i j : I) := r i+c j+(if s i=j then u i else 0)

private theorem outside {I : Type*} [Fintype I]
    (many : 5 ≤ Fintype.card I) (a b c d : I) : ∃ k : I, k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d := by
  classical
  let S := ({a,b,c,d}:Finset I)
  have size : S.card≤4 := by
    dsimp [S]; apply le_trans (card_insert_le _ _)
    have h := card_insert_le b ({c,d}:Finset I)
    have j := card_insert_le c ({d}:Finset I)
    simp only [card_singleton] at j
    omega
  by_contra! all
  have full : S=univ := eq_univ_of_forall (fun k ↦ by
    dsimp [S]; simp only [mem_insert,mem_singleton]; by_contra! h
    exact h.2.2.2 (all k h.1 h.2.1 h.2.2.1))
  rw [full,card_univ] at size; omega

/-- **The missing self-pairs leave enough background links at five addresses but not at four.**
On a finite set of at least five named addresses, both partner permutations
have no fixed point. Every log boost is positive in both fits; row and column
log gains may be any reals. Agreement off the diagonal determines the partner,
all boosts, and all row and column log gains up to opposite constant shifts.
On four addresses with two exchanged pairs, distinct positive boost profiles
can have identical visible readings, even with the same partners.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan assigns keys to lookup addresses. The two independent sources of gain and
the missing self-pairs are part of this inverse problem. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (many : 5 ≤ Fintype.card I)
    (s t : Equiv.Perm I) (r c u R C U : I → ℝ) (free : ∀ i, s i ≠ i ∧ t i ≠ i)
    (boost : ∀ i, 0 < u i ∧ 0 < U i) :
    ((∀ i j,i≠j → reading s r c u i j=reading t R C U i j) ↔
      s=t ∧ u=U ∧ ∃ k : ℝ,(∀ i,R i=r i+k) ∧ ∀ j,C j=c j-k) ∧
      (let p : Bool × Bool ≃ Bool × Bool := ⟨fun x ↦ (x.1,!x.2), fun x ↦ (x.1,!x.2), fun x ↦ by
          simp, fun x ↦ by simp⟩
       let shift := fun i : Bool × Bool ↦ if i.1 then (1:ℝ) else -1
       (∀ i,0<3-2*shift i) ∧ (∃ i,3-2*shift i≠3) ∧ ∀ i j,i≠j →
       reading p (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 3) i j=reading p shift shift (fun i ↦
           3-2*shift i) i j) := by
  classical
  have best (s t : Equiv.Perm I) (r c u : I → ℝ) (positive : ∀ i,0<u i) (ne : s≠t) :
      (∑ i,reading s r c u i (t i))<∑ i,reading s r c u i (s i) := by
    obtain ⟨i,diff⟩ : ∃ i,s i≠t i := by by_contra! eq; exact ne (Equiv.ext eq)
    have loss : (∑ i,if s i=t i then u i else 0)<∑ i,u i := by
      apply sum_lt_sum; · intro j _; split <;> grind
      · exact ⟨i,mem_univ _,by simpa [diff] using positive i⟩
    simp only [reading,sum_add_distrib,ite_true]
    linarith only [loss,Equiv.sum_comp t c,Equiv.sum_comp s c]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs
    have eq : s=t := by
      by_contra ne; have l := best s t r c u (fun i ↦ (boost i).1) ne
      have v := best t s R C U (fun i ↦ (boost i).2) (Ne.symm ne)
      have h (k : I → I) (n : ∀ i,k i≠i) := sum_congr (s₁:=univ) rfl (fun i _ ↦ obs i (k i) (n
          i).symm)
      rw [h (fun i ↦ t i) (fun i ↦ (free i).2),h (fun i ↦ s i) (fun i ↦ (free i).1)] at l
      exact (not_lt_of_gt l) v
    subst t
    have base i j (h : i≠j) (k : s i≠j) : r i+c j=R i+C j := by
      simpa [reading,k] using obs i j h
    obtain ⟨o⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    let k := R o-r o
    have rows i : R i=r i+k := by
      obtain ⟨j,h1,h2,h3,h4⟩ := outside many i o (s i) (s o)
      dsimp [k]
      linarith only [base i j h1.symm h3.symm,base o j h2.symm h4.symm]
    have cols j : C j=c j-k := by
      obtain ⟨i,h,g,_,_⟩ := outside many j (s.symm j) j j
      have ne : s i≠j := fun eq ↦ g (by rw [←eq,Equiv.symm_apply_apply])
      linarith only [base i j h ne,rows i]
    refine ⟨rfl,funext fun i ↦ ?_,k,rows,cols⟩
    have h := obs i (s i) (free i).1.symm
    simp only [reading,ite_true] at h
    linarith only [h,rows i,cols (s i)]
  · rintro ⟨rfl,rfl,k,rw',cw⟩ i j _; unfold reading; rw [rw',cw]; ring
  · intro p shift; refine ⟨?_,⟨(true,true),by norm_num [shift]⟩,?_⟩
    · intro i; rcases i with ⟨a,b⟩; cases a <;> norm_num [shift]
    · rintro ⟨a,b⟩ ⟨c,d⟩ ne
      cases a <;> cases b <;> cases c <;> cases d <;> norm_num [reading,p,shift] at *

end MathlibExt.Probability.OffdiagonalBoostedAddressMatching
