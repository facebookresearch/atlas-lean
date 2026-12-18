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
open Finset Set
open scoped BigOperators

/-- **Cohort means and third centered moments determine two common signal endpoints.**
In three cohorts a signal takes the same two ordered values, but the mixing fractions
may differ. Each cohort adds independent finitely supported noise with mean and third moment zero;
its variance is unreported. Three different cohort means and the three signed, unscaled third
central moments determine both endpoints and all mixing fractions. The noises need not have a common
law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces expectations on a finite product
space. Three-cohort endpoint reconstruction using signed third centered moments despite
symmetric background noise is proved here. -/
theorem three_cohort_skew_endpoints {I : Type*} [Fintype I] (a b : ℝ) (ab : a < b)
    (p : Fin 3 → ℝ) (w e : Fin 3 → I → ℝ) (mass : ∀ j, ∑ i, w j i = 1)
    (center : ∀ j, ∑ i, w j i * e j i = 0) (third : ∀ j, ∑ i, w j i * (e j i) ^ 3 = 0) :
    let M := fun j => ∑ i,w j i*((1-p j)*(a+e j i)+p j*(b+e j i))
    let C := fun j => ∑ i,w j i*((1-p j)*(a+e j i-M j)^3+p j*(b+e j i-M j)^3)
    let Y := fun j => C j-2*(M j)^3
    let slope := fun i j => (Y i-Y j)/(M i-M j)
    let S := (slope 0 1-slope 1 2)/(3*(M 2-M 0))
    let P := (slope 0 1+3*S*(M 0+M 1)-S^2)/2
    Function.Injective M → S=a+b ∧ P=a*b ∧
      (∀ j,(M j-a)/(b-a)=p j) ∧ ∀ A B : ℝ,A<B → A+B=S → A*B=P → A=a ∧ B=b := by
  intro M C Y slope S P inj; let mu := fun j => (1-p j)*a+p j*b
  have mean j : M j=mu j := by
    have pt i : w j i*((1-p j)*(a+e j i)+p j*(b+e j i))=w j i*mu j+w j i*e j i := by
      dsimp [mu]; ring
    dsimp only [M]; simp_rw [pt]; rw [sum_add_distrib,center,←sum_mul,mass,one_mul,add_zero]
  have cum j : C j=(M j-a)*(b-M j)*(a+b-2*M j) := by
    let t := M j; let V := (1-p j)*(a-t)^2+p j*(b-t)^2
    have pt i : w j i*((1-p j)*(a+e j i-t)^3+p j*(b+e j i-t)^3)=
        w j i*((t-a)*(b-t)*(a+b-2*t))+3*V*(w j i*e j i)+w j i*(e j i)^3 := by
      dsimp only [V,t]; rw [mean]; dsimp [mu]; ring
    change (∑ i,w j i*((1-p j)*(a+e j i-t)^3+p j*(b+e j i-t)^3))=_
    simp_rw [pt]; rw [sum_add_distrib,sum_add_distrib,←sum_mul,←mul_sum,third,center,mass]; ring
  have y j : Y j= -3*(a+b)*(M j)^2+((a+b)^2+2*a*b)*M j-a*b*(a+b) := by
    dsimp only [Y]; rw [cum]; ring
  have sl i j (ne : i≠j) : slope i j= -3*(a+b)*(M i+M j)+(a+b)^2+2*a*b := by
    apply (div_eq_iff (sub_ne_zero.mpr (inj.ne ne))).mpr; rw [y,y]; ring
  have s : S=a+b := by
    dsimp only [S]; rw [sl 0 1 (by decide),sl 1 2 (by decide)]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (inj.ne (by decide))))).mpr; ring
  have prod : P=a*b := by dsimp only [P]; rw [s,sl 0 1 (by decide)]; ring
  refine ⟨s,prod,fun j => ?_,fun A B lt sum v => ?_⟩
  · rw [mean]; apply (div_eq_iff (sub_ne_zero.mpr ab.ne')).mpr; dsimp only [mu]; ring
  · rw [s] at sum; rw [prod] at v
    have root : (A-a)*(A-b)=0 := by linear_combination A*sum-v
    rcases mul_eq_zero.mp root with x|x
    · exact ⟨sub_eq_zero.mp x,by linarith only [x,sum]⟩
    · exfalso; linarith only [x,sum,ab,lt]

end MathlibExt.Probability
