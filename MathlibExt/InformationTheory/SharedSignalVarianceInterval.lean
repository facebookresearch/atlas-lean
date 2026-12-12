/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **The identified interval for a common signal variance with two correlated noise readings.**
Two centered readings have variances $A,B$ and covariance $C$. A shared uncorrelated signal
of variance $t$ subtracts $t$ from every entry of the observed covariance matrix. Without
assuming independent measurement errors, the feasible signal variances are exactly $[0,U]$.
For $D=A+B-2C>0$, the upper endpoint is $U=(AB-C^2)/D$, also the smallest variance of any
linear blend with coefficients summing to one. The unique minimizing coefficient on the
first reading is $(B-C)/D$. When $D=0$ the two readings coincide in mean square, $U=A$, and
all blends tie. Every feasible residual covariance has the two-square representation below.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (quadratic loss in a linear observation model).
Proved here: the sharp common-variance interval and its relation to optimal linear fusion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_signal_variance_interval (A B C : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (psd : C ^ 2 ≤ A * B) :
    let D := A+B-2*C
    let U := if D=0 then A else (A*B-C^2)/D
    let w := (B-C)/D
    let Q := fun u v : ℝ => A*u^2+2*C*u*v+B*v^2
    let ok := fun t : ℝ => 0≤t ∧ ∀ u v : ℝ,0≤Q u v-t*(u+v)^2
    0≤D ∧ 0≤U ∧ (∀ t,ok t ↔ t∈Set.Icc 0 U) ∧
      (∀ t u v,Q u v-t*(u+v)^2=(U-t)*(u+v)^2+D*(u-w*(u+v))^2) ∧
      ∀ u : ℝ,U≤Q u (1-u) ∧ (Q u (1-u)=U ↔ D=0 ∨ u=w) := by
  intro D U w Q ok
  have id : D*(A+B+2*C)=(A-B)^2+4*(A*B-C^2) := by dsimp only [D]; ring
  have dn : 0≤D := by
    by_contra! neg; have cp : 0<C := by dsimp only [D] at neg; linarith only [ha,hb,neg]
    have bad := mul_neg_of_neg_of_pos neg (by linarith only [ha,hb,cp] : 0<A+B+2*C)
    linarith only [bad,id,psd,sq_nonneg (A-B)]
  have un : 0≤U := by
    dsimp only [U]; split <;> first | exact ha | exact div_nonneg (sub_nonneg.mpr psd) dn
  have dec (t u v : ℝ) : Q u v-t*(u+v)^2=(U-t)*(u+v)^2+D*(u-w*(u+v))^2 := by
    dsimp only [U,Q,w]; split
    next eq =>
      have same : A=B := by rw [eq,zero_mul] at id; nlinarith only [sq_nonneg (A-B),id,psd]
      have common : C=A := by dsimp only [D] at eq; linarith only [eq,same]
      rw [eq,zero_mul,common,same]; ring
    next ne => field_simp [ne]; dsimp only [D]; ring
  have blend u : Q u (1-u)=U+D*(u-w)^2 := by simpa using dec 0 u (1-u)
  refine ⟨dn,un,?_,dec,?_⟩
  · intro t; constructor
    · rintro ⟨tn,all⟩; have z := all w (1-w); rw [blend] at z
      exact ⟨tn,by linarith only [z]⟩
    · rintro ⟨tn,ub⟩; refine ⟨tn,fun u v => ?_⟩; rw [dec]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ub) (sq_nonneg _)) (mul_nonneg dn (sq_nonneg _))
  · intro u; rw [blend]; refine ⟨le_add_of_nonneg_right (mul_nonneg dn (sq_nonneg _)),?_⟩
    constructor
    · intro e; have z : D*(u-w)^2=0 := by linarith only [e]
      exact (mul_eq_zero.mp z).imp (fun h => h) (fun h => sub_eq_zero.mp (sq_eq_zero_iff.mp h))
    · rintro (eq|eq) <;> simp [eq]

end InformationTheory
