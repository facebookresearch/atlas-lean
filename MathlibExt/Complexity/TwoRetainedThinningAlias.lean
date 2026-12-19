/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Zero and two retained events distinguish a factorial count law only up to parity.**
Give the count $j$ positive mass $p_j$ and retain events independently with probability
$r\in(0,1)$. As functions of the discarded count $j$, let $U,V$ be the joint masses
for retaining zero and two events. Their normalized shapes coincide exactly when
$V=cU$ for some $c>0$. This occurs exactly when $j!p_j$ is geometric with a common
positive step ratio on each parity class, but with freely different starting masses.
Thus comparing these two conditional readings alone does not certify a Poisson law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. The characterization of laws for which the number discarded looks identical
after zero or two retained events is proved here. -/
theorem two_retained_thinning_alias (p : ℕ → ℝ) (pp : ∀ i, 0 < p i) (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    let a := fun j : ℕ => (j.factorial:ℝ)*p j
    let U := fun j : ℕ => p j*(1-r)^j
    let V := fun j : ℕ => p (j+2)*((j+2).choose 2:ℝ)*r^2*(1-r)^j
    ((∃ s>0,∀ j,V j=s*U j) ↔ ∃ z>0,∀ k : ℕ,
      a (2*k)=p 0*z^k ∧ a (2*k+1)=p 1*z^k) ∧
      ∀ s>0,(∀ j,V j=s*U j) → s=r^2*p 2/p 0 ∧
        ((∃ t>0,∀ j,a j=p 0*t^j) ↔ (p 1)^2=(2*s/r^2)*(p 0)^2) := by
  intro a U V; have q := sub_pos.mpr hr.2; have rr := (sq_pos_of_pos hr.1).ne'
  have pj (j : ℕ) : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  have fac (j : ℕ) : ((j+2).factorial:ℝ)=(j+2:ℝ)*(j+1)*(j.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.factorial_succ]; push_cast; ring
  have step s j : V j=s*U j ↔ a (j+2)=(2*s/r^2)*a j := by
    dsimp only [V,U,a]; rw [Nat.cast_choose_two,fac]; push_cast
    rw [show 2*s/r^2*((j.factorial:ℝ)*p j)=
        (2*s*((j.factorial:ℝ)*p j))/r^2 by ring,eq_div_iff rr]
    rw [←mul_assoc s (p j) ((1-r)^j),mul_left_inj' (pow_pos q j).ne']
    constructor <;> intro h
    · linear_combination 2*(j.factorial:ℝ)*h
    · apply mul_right_cancel₀ (pj j).ne'; linear_combination h/2
  have form z (nextStep : ∀ j,a (j+2)=z*a j) k :
      a (2*k)=p 0*z^k ∧ a (2*k+1)=p 1*z^k := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [Nat.mul_succ,nextStep,show 2*k+2+1=2*k+1+2 by omega,nextStep,ih.1,ih.2,pow_succ]
      constructor <;> ring
  have back z (f : ∀ k,a (2*k)=p 0*z^k ∧ a (2*k+1)=p 1*z^k) j : a (j+2)=z*a j := by
    let k := j/2; by_cases e : j%2=0
    · have id : j=2*k := by dsimp only [k]; omega
      rw [id,show 2*k+2=2*(k+1) by omega,(f _).1,(f _).1,pow_succ]; ring
    · have id : j=2*k+1 := by dsimp only [k]; omega
      rw [id,show 2*k+1+2=2*(k+1)+1 by omega,(f _).2,(f _).2,pow_succ]; ring
  constructor
  · constructor
    · rintro ⟨s,ps,h⟩
      exact ⟨_,div_pos (by positivity) (sq_pos_of_pos hr.1),form _ (fun j => (step s j).mp (h j))⟩
    · rintro ⟨z,pz,h⟩; refine ⟨z*r^2/2,by positivity,fun j => (step _ _).mpr ?_⟩
      rw [show 2*(z*r^2/2)/r^2=z by field_simp [hr.1.ne']]; exact back z h j
  · intro s ps h; have nextStep j := (step s j).mp (h j); have c := h 0
    norm_num [U,V] at c; refine ⟨(eq_div_iff (pp 0).ne').mpr (by linarith only [c]),?_⟩
    constructor
    · rintro ⟨t,_,all⟩; have v := all 1; have w := nextStep 0
      rw [all 2,all 0] at w; simp only [pow_zero,mul_one] at w; simp [a] at v
      linear_combination (p 1+p 0*t)*v+p 0*w
    · intro square; let t := p 1/p 0; have pt : 0<t := div_pos (pp 1) (pp 0)
      have t2 : t^2=2*s/r^2 := by dsimp only [t]; rw [div_pow,square]; field_simp [(pp 0).ne']
      refine ⟨t,pt,?_⟩; intro j; induction j using Nat.twoStepInduction with
      | zero => simp [a]
      | one => dsimp only [a,t]; norm_num; field_simp [(pp 0).ne']
      | more j hj _ => rw [nextStep,←t2,hj,pow_add]; ring

end MathlibExt.Probability
