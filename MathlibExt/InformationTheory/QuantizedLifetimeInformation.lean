/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Information in the last bit of a quantized exponential lifetime.**
For an exponential time of rate $r>0$, a clock of step $d>0$ records its integer bin. Put
$q=\exp(-rd)$. The bin carries $d^2q/(1-q)^2$ Fisher information about the rate. Its low
bit and its reading on a clock twice as coarse are independent. Dropping that bit reduces
information by exactly $d^2q/(1+q)^2$; the retained fraction is $4q/(1+q)^2<1$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential density), and §2.6, pp. 36–37
(local Fisher information).
Proved here: the bin score, independent low bit and exact resolution loss.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem quantized_lifetime_information (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    let q := exp (-r*d)
    let mass := fun (s t : ℝ) (k : ℕ) => (1-exp (-s*t))*exp (-s*t)^k
    let score := fun t (k : ℕ) => t*(exp (-r*t)/(1-exp (-r*t))-k)
    let J := fun t => ∑' k : ℕ, mass r t k*(score t k)^2
    (∀ k : ℕ,HasDerivAt (fun s => mass s d k) (mass r d k*score d k) r) ∧
      (∀ j : ℕ, mass r d (2*j)=mass r (2*d) j/(1+q) ∧
        mass r d (2*j+1)=mass r (2*d) j*q/(1+q)) ∧
      J d=d^2*q/(1-q)^2 ∧ J d-J (2*d)=d^2*q/(1+q)^2 ∧ J (2*d)/J d=4*q/(1+q)^2 ∧ J (2*d)<J d := by
  intro q mass score J
  have range t (ht : 0<t) : exp (-r*t) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) ht)⟩
  have qp : 0<q := (range d hd).1; have ql : q<1 := (range d hd).2
  have two : exp (-r*(2*d))=q^2 := by
    dsimp only [q]; rw [show -r*(2*d)= -r*d+(-r*d) by ring,exp_add]; ring
  have info t (ht : 0<t) : J t=t^2*exp (-r*t)/(1-exp (-r*t))^2 := by
    let x := exp (-r*t); have xb := range t ht
    have h : ‖x‖<1 := by rw [Real.norm_eq_abs,abs_of_pos xb.1]; exact xb.2
    let u := x/(1-x)
    have e₀ := hasSum_geometric_of_lt_one xb.1.le xb.2
    have e₁ := hasSum_coe_mul_geometric_of_norm_lt_one h
    have e₂ := hasSum_sq_mul_geometric_of_norm_lt_one h
    have s := ((e₂.sub (e₁.mul_left (2*u))).add (e₀.mul_left (u^2))).mul_left ((1-x)*t^2)
    dsimp only [J]; convert s.tsum_eq using 1
    · congr 1; funext k; dsimp only [mass,score,u,x]; ring
    · dsimp only [u,x]; field_simp [(sub_pos.mpr xb.2).ne']; ring
  refine ⟨?_,?_,info d hd,?_⟩
  · intro k; let f := fun s : ℝ => exp (-s*d)
    have der : HasDerivAt f (-d*q) r := by
      convert ((((hasDerivAt_id r).neg.mul_const d).exp)) using 1 <;> dsimp [f,q]; ring
    have e := (der.const_sub 1).mul (der.pow k); convert e using 1
    change (1-q)*q^k*(d*(q/(1-q)-k))=_; change _= -(-d*q)*q^k+(1-q)*(k*q^(k-1)*(-d*q))
    cases k with
    | zero => simp; field_simp [(sub_pos.mpr ql).ne']
    | succ k =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]; field_simp [(sub_pos.mpr ql).ne']; ring
  · intro j; dsimp only [mass]; rw [two]; change (1-q)*q^(2*j)=_ ∧ (1-q)*q^(2*j+1)=_
    rw [pow_succ,pow_mul]; constructor <;> field_simp [show 1+q≠0 by positivity] <;> ring
  · have h := info (2*d) (by positivity); rw [two] at h
    rw [info d hd,h]; change d^2*q/(1-q)^2-(2*d)^2*q^2/(1-q^2)^2=_ ∧ _
    have less : q^2<1 := by nlinarith only [mul_pos (sub_pos.mpr ql) (show 0<1+q by positivity)]
    have nz := (sub_pos.mpr less).ne'; have nq := (sub_pos.mpr ql).ne'
    have eq : d^2*q/(1-q)^2-(2*d)^2*q^2/(1-q^2)^2=d^2*q/(1+q)^2 := by field_simp [nz,nq]; ring
    refine ⟨eq,?_,?_⟩
    · change ((2*d)^2*q^2/(1-q^2)^2)/(d^2*q/(1-q)^2)=_; field_simp [nz,nq,qp.ne',hd.ne']; ring
    · change (2*d)^2*q^2/(1-q^2)^2<d^2*q/(1-q)^2
      linarith only [eq,show 0<d^2*q/(1+q)^2 by positivity]

end InformationTheory
