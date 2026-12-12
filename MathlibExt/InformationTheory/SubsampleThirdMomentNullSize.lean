/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **The cubic moment of a centered panel total changes sign at a half sample.**
Suppose a size-$m$ sampling design on $N\ge3$ records has the one-, two- and three-record
inclusion probabilities of simple random sampling. For any centered response table, the
third moment of the selected total equals the population sum of cubes times
$m(N-m)(N-2m)/(N(N-1)(N-2))$. Thus a half sample erases all third-moment information,
while a nonempty smaller sample preserves the sign and a larger proper sample reverses it.
Only the inclusion moments through order three are required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.51, p. 186 (sampling without replacement).
Proved here: the finite-population cubic coefficient and the half-sample loss of skew.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem subsample_third_moment_null_size {I Ω : Type*} [Fintype I] [Fintype Ω]
    [DecidableEq I] (x : I → ℝ) (center : ∑ i, x i = 0) (w : Ω → ℝ) (inc : Ω → I → ℝ)
    (m : ℕ) (hm : 0 < m) (proper : m < Fintype.card I) (n3 : 3 ≤ Fintype.card I) :
    let N : ℝ := Fintype.card I; let M : ℝ := m
    let a := M/N; let b := M*(M-1)/(N*(N-1)); let c := M*(M-1)*(M-2)/(N*(N-1)*(N-2))
    let moment := fun i j k => ∑ s,w s*(inc s i*inc s j*inc s k)
    (∀ i j k,moment i j k=(if i=j ∧ j=k then a else if i=j ∨ j=k ∨ i=k then b else c)) →
    let Z := ∑ s,w s*(∑ i,x i*inc s i)^3
    let Q := ∑ i,(x i)^3
    let v := M*(N-M)*(N-2*M)/(N*(N-1)*(N-2))
    Z=v*Q ∧ (v=0 ↔ N=2*M) ∧ (v>0 ↔ 2*M<N) ∧ (v<0 ↔ N<2*M) := by
  classical
  intro N M a b c moment obs Z Q v
  have np : 3≤N := by dsimp only [N]; exact_mod_cast n3
  have mp : 0<M := by dsimp only [M]; exact_mod_cast hm
  have less : M<N := by dsimp only [M,N]; exact_mod_cast proper
  have denom : 0<N*(N-1)*(N-2) := by
    have h1 : 0<N-1 := by linarith
    have h2 : 0<N-2 := by linarith
    have h0 : 0<N := by linarith
    positivity
  let K := fun (i j k : I) => c+(if i=j then b-c else 0)+(if i=k then b-c else 0)+
    (if j=k then b-c else 0)+(if i=j ∧ j=k then a-3*b+2*c else 0)
  have table i j k : moment i j k=K i j k := by
    rw [obs]; dsimp only [K]
    by_cases h : i=j <;> by_cases l : i=k <;> by_cases r : j=k <;> simp_all; ring
  have expand s : w s*(∑ i,x i*inc s i)^3=∑ i,∑ j,∑ k,
      (w s*(inc s i*inc s j*inc s k))*(x i*x j*x k) := by
    let F := fun i => x i*inc s i
    have row i j k : (w s*(inc s i*inc s j*inc s k))*(x i*x j*x k)=(w s*F i)*(F j*F k) := by
      dsimp only [F]; ring
    simp_rw [row,←mul_sum,←sum_mul,←mul_sum]; change w s*(∑ i,F i)^3=_; ring
  have exactZ : Z=∑ i,∑ j,∑ k,moment i j k*(x i*x j*x k) := by
    dsimp only [Z]; simp_rw [expand]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_comm]; apply sum_congr rfl; intro k _
    dsimp only [moment]; rw [sum_mul]
  have cp0 : 0<N := by linarith only [np]
  have cp1 : 0<N-1 := by linarith only [np]
  have cp2 : 0<N-2 := by linarith only [np]
  have coeff : a-3*b+2*c=v := by
    dsimp only [a,b,c,v]; field_simp [cp0.ne',cp1.ne',cp2.ne']; ring
  have all i j : (∑ k,K i j k*(x i*x j*x k))=
      (b-c)*(x i*x j*x i)+(b-c)*(x i*x j*x j)+
        (if i=j then (a-3*b+2*c)*(x i)^3 else 0) := by
    dsimp only [K]; simp_rw [add_mul,sum_add_distrib,ite_mul,zero_mul]
    simp only [←mul_assoc,←mul_sum,center,mul_zero,zero_add,sum_ite_eq,mem_univ,ite_true]
    by_cases h : i=j <;> simp [h,eq_comm,←mul_sum,center]; ring
  rw [exactZ]; simp_rw [table,all,sum_add_distrib]; rw [←coeff]
  constructor
  · have first i : (∑ j,(b-c)*(x i*x j*x i))=0 := by
      simp_rw [show ∀ j,(b-c)*(x i*x j*x i)=((b-c)*x i^2)*x j by intro; ring,
        ←mul_sum,center,mul_zero]
    have second i : (∑ j,(b-c)*(x i*x j*x j))=x i*((b-c)*∑ j,(x j)^2) := by
      simp_rw [show ∀ j,(b-c)*(x i*x j*x j)=((b-c)*x i)*(x j)^2 by intro; ring,←mul_sum]; ring
    simp_rw [first,second]; simp [Q,←sum_mul,←mul_sum,center]
  · rw [coeff]; let g := M*(N-M)/(N*(N-1)*(N-2))
    have gp : 0<g := div_pos (mul_pos mp (sub_pos.mpr less)) denom
    have factor : v=g*(N-2*M) := by dsimp only [v,g]; ring
    rw [factor]; refine ⟨by simp [gp.ne',sub_eq_zero],?_,?_⟩
    · change 0<g*(N-2*M) ↔ 2*M<N; rw [mul_pos_iff_of_pos_left gp,sub_pos]
    · calc g*(N-2*M)<0 ↔ g*(N-2*M)<g*0 := by rw [mul_zero]
           _ ↔ N<2*M := by rw [mul_lt_mul_iff_right₀ gp,sub_neg]

end InformationTheory
