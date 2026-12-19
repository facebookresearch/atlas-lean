/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **When is a directional circular reporting error identifiable?**
Each class on a cycle reports itself or its successor. Write $r_i>0$ for the odds of a
shift and $x_i$ for the mass retained in class $i$; its true mass is $(1+r_i)x_i$.
The reported mass at the next class is $r_ix_i+x_{i+1}$. The cyclic inverse is unique
unless the cycle has even length and the product of the shift odds is one. In that case
there are distinct strictly positive cyclic mass profiles with identical reports and the
same total true mass. Otherwise the displayed formula recovers the initial retained mass
from all the reported masses and determines every subsequent one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §3.3, Example 3.7, p. 50 (finite additive channels).
Proved here: the location-dependent cyclic inverse and its positive indistinguishable laws.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cyclic_report_identification (n : ℕ) (r : ℕ → ℝ) (pos : ∀ i, 0 < r i) :
    let N := n+1
    let T := fun k => ∏ i ∈ range k,-r i
    let read : (ℕ → ℝ) → ℝ → ℕ → ℝ := fun y a => Nat.rec a (fun i x => y i-r i*x)
    (∀ y a k,read y a k=read y 0 k+T k*a) ∧
      (T N=1 ↔ Even N ∧ (∏ i ∈ range N,r i)=1) ∧
      (∀ y a,T N≠1 → (read y a N=a ↔ a=read y 0 N/(1-T N))) ∧
      (T N=1 → ∃ x z : ℕ → ℝ,x 0≠z 0 ∧ x N=x 0 ∧ z N=z 0 ∧
        (∀ i,0<x i ∧ 0<z i) ∧ (∀ i,r i*x i+x (i+1)=r i*z i+z (i+1)) ∧
        (∑ i ∈ range N,(1+r i)*x i)=(∑ i ∈ range N,(1+r i)*z i)) := by
  intro N T read
  have step k : T (k+1)=T k*(-r k) := prod_range_succ _ k
  have affine y a k : read y a k=read y 0 k+T k*a := by
    induction k with
    | zero => simp [read,T]
    | succ k ih => change y k-r k*read y a k=(y k-r k*read y 0 k)+T (k+1)*a
                   rw [ih,step]; ring
  have sign : T N=(-1:ℝ)^N*∏ i ∈ range N,r i := by
    dsimp only [T]; simp_rw [←neg_one_mul (r _)]; rw [prod_mul_distrib]; simp
  refine ⟨affine,?_,?_,?_⟩
  · have pr : 0<∏ i ∈ range N,r i := prod_pos fun _ _ => pos _
    rcases Nat.even_or_odd N with e|o
    · rw [sign,e.neg_one_pow,one_mul]; simp [e]
    · have no := Nat.not_even_iff_odd.mpr o; rw [sign,o.neg_one_pow]; simp [no]; linarith
  · intro y a nt; rw [affine y a N,eq_div_iff (sub_ne_zero.mpr nt.symm)]
    constructor <;> intro h <;> linarith only [h]
  · intro singular
    let x := fun i => 1+|T i|
    let z := fun i => x i+T i
    have t0 : T 0=1 := by simp [T]
    have xN : x N=x 0 := by simp [x,singular,t0]
    refine ⟨x,z,by simp [z,t0],xN,by simp [z,xN,singular,t0],?_,?_,?_⟩
    · intro i; have h := neg_abs_le (T i); dsimp only [z,x]
      constructor <;> linarith [abs_nonneg (T i)]
    · intro i; dsimp only [z]; rw [step]; ring
    · have telesc k : (∑ i ∈ range k,(1+r i)*T i)=T 0-T k := by
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ,ih,step]; ring
      simp_rw [show ∀ i,(1+r i)*z i=(1+r i)*x i+(1+r i)*T i by intro i; dsimp only [z]; ring,
        sum_add_distrib,telesc,singular,t0]; ring

end InformationTheory
