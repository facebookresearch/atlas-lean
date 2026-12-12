/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Imputing a missing sign between two observations of a symmetric binary Markov chain.**
The middle sign is fair. Given it, the left and right endpoints are independent sign
channels with attenuations $u,v\in(0,1)$. For observed signs $a,b$, their conditional mean
report for the middle is $(ua+vb)/(1+uvab)$. Among all four-entry report tables this is the
unique least-squared-error rule. Its risk is $(1-u^2)(1-v^2)/(1-u^2v^2)$. With the end-to-end
attenuation $g=uv$ held fixed, the largest optimal risk is $(1-g)/(1+g)$, attained only at
equal side attenuations. The exact deficit from that value is $(u-v)^2/(1-g^2)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.32, p. 181, poses an entropy-rate problem for a binary hidden
Markov model. Proved here: the bridge imputation risk and its dependence on gap asymmetry.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_bridge_middle_risk (u v : ℝ) (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) :
    let s := fun i : Bool => if i then (1:ℝ) else -1
    let p := fun i a b => (1+u*s i*s a)*(1+v*s i*s b)/8
    let H := fun a b => (u*s a+v*s b)/(1+u*v*s a*s b)
    let K := fun h : Bool → Bool → ℝ => ∑ a,∑ b,∑ i,p i a b*(s i-h a b)^2
    let R := (1-u^2)*(1-v^2)/(1-(u*v)^2)
    K H=R ∧ ∀ h,K h-K H=(∑ a,∑ b,(1+u*v*s a*s b)/4*(h a b-H a b)^2) ∧
      K H≤K h ∧ (K H=K h ↔ h=H) ∧
      (1-u*v)/(1+u*v)-K H=(u-v)^2/(1-(u*v)^2) ∧ (K H=(1-u*v)/(1+u*v) ↔ u=v) := by
  intro s p H K R
  have uv := mul_pos hu.1 hv.1
  have small : u*v<1 := (mul_lt_of_lt_one_right hu.1 hv.2).trans hu.2
  have m : 0<1-u*v := sub_pos.mpr small; have a : 0<1+u*v := by linarith only [uv]
  have fac : 1-(u*v)^2=(1-u*v)*(1+u*v) := by ring
  have d := mul_pos m a
  have mass i j : 0<1+u*v*s i*s j := by
    cases i <;> cases j <;> norm_num [s] <;> linarith only [m,a]
  have row i j : (∑ z,p z i j*(s z-H i j)^2)=(1+u*v*s i*s j)/4*(1-(H i j)^2) := by
    rw [Fintype.sum_bool]; cases i <;> cases j <;> norm_num [p,s,H] <;>
      field_simp [m.ne',a.ne',show 1+ -(u*v)≠0 by linarith only [m]] <;> ring_nf
  have base : K H=R := by
    dsimp only [K]; simp_rw [row]; simp only [Fintype.sum_bool]; dsimp only [R,H,s]
    norm_num; rw [fac]; have s₁ : 1-u*v*2+u^2*v^2≠0 := by nlinarith only [sq_pos_of_pos m]
    have s₂ : 1+u*v*2+u^2*v^2≠0 := by nlinarith only [sq_pos_of_pos a]
    field_simp [m.ne',a.ne']; ring_nf; field_simp [s₁,s₂,m.ne',a.ne']; ring
  refine ⟨base,?_⟩; intro h
  have gap i j : (∑ z,p z i j*(s z-h i j)^2)-(∑ z,p z i j*(s z-H i j)^2)=
      (1+u*v*s i*s j)/4*(h i j-H i j)^2 := by
    simp only [Fintype.sum_bool]; cases i <;> cases j <;> norm_num [p,s,H] <;>
      field_simp [m.ne',a.ne',show 1+ -(u*v)≠0 by linarith only [m]] <;> ring_nf
  have law : K h-K H=∑ i,∑ j,(1+u*v*s i*s j)/4*(h i j-H i j)^2 := by
    dsimp only [K]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [←sum_sub_distrib]; exact sum_congr rfl (fun j _ => gap _ _)
  have non i j : 0≤(1+u*v*s i*s j)/4*(h i j-H i j)^2 :=
    mul_nonneg (by linarith only [mass i j]) (sq_nonneg _)
  have dist : (1-u*v)/(1+u*v)-K H=(u-v)^2/(1-(u*v)^2) := by
    rw [base]; dsimp only [R]; rw [fac]; field_simp; ring
  refine ⟨law,sub_nonneg.mp (law ▸ sum_nonneg (fun i _ => sum_nonneg (fun j _ => non i j))),
    ?_,dist,?_⟩
  · constructor
    · intro e; rw [e,sub_self] at law; funext i j
      have rows := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => non i j))).mp
        law.symm
      have z := (sum_eq_zero_iff_of_nonneg (fun j _ => non i j)).mp
        (rows i (mem_univ _)) j (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp z).resolve_left (by linarith only [mass i j])))
    · rintro rfl; rfl
  · constructor
    · intro e; rw [e,sub_self] at dist
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((div_eq_zero_iff.mp dist.symm).resolve_right (fac ▸ d.ne')))
    · intro e; rw [e] at dist ⊢; rw [sub_self,zero_pow (by decide : 2≠0),zero_div] at dist
      linarith only [dist]

end InformationTheory
