/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Erasing equal pairs and both source tags still permits categorical calibration.**
Draw independently from two different positive source laws on a finite alphabet. Keep
only unequal labels and forget which source produced which one. Suppose that after
removing any one label, the remaining cross readings have an invertible two-by-two
minor whose row and column labels are disjoint. Even if the rejection rate is lost,
the retained pair frequencies identify both laws up to a single global interchange.
The unknown common scale of the off-diagonal readings is identifiable as well.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, uses equality of independent draws. The
recovery of two source laws after discarding both the tags and all equal pairs is proved here. -/
theorem anonymous_distinct_pair_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (p q P Q : I → ℝ) (z Z : ℝ) (pz : 0 < z) (pZ : 0 < Z) (diff : p ≠ q)
    (law : ∀ x ∈ [p, q, P, Q], (∀ i, 0 < x i) ∧ (∑ i, x i) = 1) :
    let M := fun (a b : I → ℝ) i j => a i*b j+b i*a j
    (∀ i,∃ r s u v : I,i∉({r,s,u,v}:Finset I) ∧ Disjoint ({r,s}:Finset I) {u,v} ∧
      M p q r u*M p q s v≠M p q r v*M p q s u) →
      ((∀ i j,i≠j → M p q i j/z=M P Q i j/Z) ↔ z=Z ∧ ((p=P ∧ q=Q) ∨ (p=Q ∧ q=P))) := by
  classical
  intro M minors
  have norm (x : I → ℝ) (hx : x∈[p,q,P,Q]) := (law x hx).2
  have row (a b : I → ℝ) i : (∑ j,M a b i j)=a i*(∑ j,b j)+b i*(∑ j,a j) := by
    dsimp only [M]; rw [sum_add_distrib,←mul_sum,←mul_sum]
  constructor
  · intro obs; let k := z/Z; let A := fun i => k*P i
    have res i j : M A Q i j=k*M P Q i j := by dsimp only [A,M]; ring
    have off i j (h : i≠j) : M p q i j=M A Q i j := by
      rw [res]; have eq := (div_eq_div_iff pz.ne' pZ.ne').mp (obs i j h)
      dsimp only [k]; field_simp [pZ.ne']; linarith only [eq]
    have minor (a b : I → ℝ) i r s u v :
        M a b i i*(M a b r u*M a b s v-M a b r v*M a b s u)=
          M a b i u*(M a b r i*M a b s v-M a b r v*M a b s i)-
          M a b i v*(M a b r i*M a b s u-M a b r u*M a b s i) := by dsimp only [M]; ring
    have all i j : M p q i j=M A Q i j := by
      by_cases h : i=j
      · subst j; obtain ⟨r,s,u,v,away,dis,nz⟩ := minors i
        simp only [mem_insert,mem_singleton,not_or] at away
        have ru : r≠u := fun eq => Finset.disjoint_left.mp dis (show r∈({r,s}:Finset I) by simp)
          (by simp [eq])
        have rv : r≠v := fun eq =>
          Finset.disjoint_left.mp dis (by simp : r∈({r,s}:Finset I)) (by simp [eq])
        have su : s≠u := fun eq =>
          Finset.disjoint_left.mp dis (by simp : s∈({r,s}:Finset I)) (by simp [eq])
        have sv : s≠v := fun eq =>
          Finset.disjoint_left.mp dis (by simp : s∈({r,s}:Finset I)) (by simp [eq])
        apply mul_right_cancel₀ (sub_ne_zero.mpr nz)
        have f := minor p q i r s u v
        rw [off _ _ ru,off _ _ rv,off _ _ su,off _ _ sv] at f ⊢
        rw [off _ _ away.2.2.1,off _ _ away.2.2.2,off _ _ (Ne.symm away.1),
          off _ _ (Ne.symm away.2.1)] at f
        exact f.trans (minor A Q i r s u v).symm
      · exact off _ _ h
    have sumA : ∑ i,A i=k := by dsimp only [A]; rw [←mul_sum,norm P (by simp),mul_one]
    have rows i : p i+q i=k*(P i+Q i) := by
      have eq := sum_congr rfl (fun j (_ : j∈(univ:Finset I)) => all i j)
      rw [row,row,norm p (by simp),norm q (by simp),norm Q (by simp),sumA] at eq
      dsimp only [A] at eq; linarith only [eq]
    have sum := sum_congr rfl fun i (_ : i∈(univ:Finset I)) => rows i
    rw [sum_add_distrib,←mul_sum,sum_add_distrib,norm p (by simp),norm q (by simp),
      norm P (by simp),norm Q (by simp)] at sum
    have one : k=1 := by linarith only [sum]
    have totals i : p i+q i=P i+Q i := by simpa only [one,one_mul] using rows i
    have gram i j : (p i-q i)*(p j-q j)=(P i-Q i)*(P j-Q j) := by
      have h := all i j; rw [res,one,one_mul] at h; dsimp only [M] at h
      linear_combination (p j+q j)*(totals i)+(P i+Q i)*(totals j)-2*h
    obtain ⟨i,hi⟩ : ∃ i,p i≠q i := by by_contra! no; exact diff (funext no)
    have eq := gram i i; rw [←sq,←sq,sq_eq_sq_iff_eq_or_eq_neg] at eq
    refine ⟨(div_eq_one_iff_eq pZ.ne').mp one,?_⟩; rcases eq with eq|eq
    · left; have h j : p j-q j=P j-Q j := by
        have e := gram i j; rw [←eq] at e; exact mul_left_cancel₀ (sub_ne_zero.mpr hi) e
      exact ⟨funext fun j => by linarith only [h j,totals j],
        funext fun j => by linarith only [h j,totals j]⟩
    · right; have h j : p j-q j= -(P j-Q j) := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hi); linear_combination gram i j+(P j-Q j)*eq
      exact ⟨funext fun j => by linarith only [h j,totals j],
        funext fun j => by linarith only [h j,totals j]⟩
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> intro i j h <;> dsimp only [M]; ring

end MathlibExt.Probability
