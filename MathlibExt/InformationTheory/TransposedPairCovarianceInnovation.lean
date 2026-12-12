/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **The drift and innovation of a paired covariance under one random transposition.**
Two centered finite data columns have cross-total $T$, sums of squares $A,B$, and sum of
squared row products $H$. Transpose two distinct uniformly chosen entries of the second
column. The conditional mean of the new cross-total is $(1-2/(N-1))T$. The second moment
of its increment is $(2NH+2AB+4T^2)/(N(N-1))$. Subtracting the squared drift gives the
innovation variance; the cross-fourth moment enters with coefficient $2/(N-1)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.51, p. 186 (sampling without replacement).
Proved here: the exact transposition drift and conditional innovation variance.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem transposed_pair_covariance_innovation {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → ℝ) (cx : ∑ i, x i = 0) (cy : ∑ i, y i = 0) (hn : 1 < Fintype.card I) :
    let N : ℝ := Fintype.card I; let T := ∑ i,x i*y i
    let A := ∑ i,x i^2; let B := ∑ i,y i^2; let H := ∑ i,(x i*y i)^2
    let E := fun (f : I → I → ℝ) => (∑ i,∑ j,if i=j then 0 else f i j)/(N*(N-1))
    let S := fun i j => ∑ k,x k*y (Equiv.swap i j k)
    let μ := (1-2/(N-1))*T
    (∀ i j,S i j-T=(x i-x j)*(y j-y i)) ∧ E S=μ ∧
      E (fun i j => (S i j-μ)^2)=(2*N*H+2*A*B+4*T^2)/(N*(N-1))-(2*T/(N-1))^2 := by
  classical
  intro N T A B H E S μ; have np : 1<N := by dsimp only [N]; exact_mod_cast hn
  have pos := sub_pos.mpr np; have zN : 0<N := by linarith
  let Δ := fun i j => (x i-x j)*(y j-y i)
  have changeT i j : S i j-T=Δ i j := by
    by_cases e : i=j
    · subst j; simp [S,T,Δ]
    · have row k : x k*y (Equiv.swap i j k)-x k*y k=
          (if k=i then x i*(y j-y i) else 0)+(if k=j then x j*(y i-y j) else 0) := by
        by_cases a : k=i
        · subst k; simp [e]; ring
        · by_cases b : k=j
          · subst k; simp [a]; ring
          · simp [a,b,Equiv.swap_apply_of_ne_of_ne a b]
      dsimp only [S,T]; rw [←sum_sub_distrib]; simp_rw [row,sum_add_distrib]; simp [Δ]; ring
  have dx : (∑ i,∑ j,Δ i j)= -2*N*T := by
    have row i j : Δ i j= x i*y j+y i*x j-((x i*y i)*1+1*(x j*y j)) := by dsimp only [Δ]; ring
    simp_rw [row,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul]; simp [cx,cy,T,N]; ring
  have dx2 : (∑ i,∑ j,(Δ i j)^2)=2*N*H+2*A*B+4*T^2 := by
    have row i j : (Δ i j)^2=1*((x i*y i)^2)*1+1*1*((x j*y j)^2)+1*x i^2*y j^2+
        1*y i^2*x j^2+4*(x i*y i)*(x j*y j)-2*(x i^2*y i)*y j-2*y i*(x j^2*y j)-
        2*(x i*y i^2)*x j-2*x i*(x j*y j^2) := by dsimp only [Δ]; ring
    simp_rw [row,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul]
    simp [cx,cy,A,B,H,T,N]; ring_nf
    simp_rw [←sum_mul,cx,cy]; ring
  have full (f : I → I → ℝ) (val : ℝ) (diag : ∀ i,f i i=val) :
      E f=((∑ i,∑ j,f i j)-N*val)/(N*(N-1)) := by
    dsimp only [E]; congr 1
    have eq i j : (if i=j then 0 else f i j)=f i j-(if j=i then val else 0) := by
      by_cases h : j=i <;> simp [h,Ne.symm,diag]
    simp_rw [eq,sum_sub_distrib]; simp [N]
  have lin i j : S i j=Δ i j+T := by linarith only [changeT i j]
  have same i : S i i=T := by rw [lin]; simp [Δ]
  have mean : E S=μ := by
    rw [full S T same]; simp_rw [lin,sum_add_distrib,dx]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change (-2*N*T+N*(N*T)-N*T)/(N*(N-1))=_
    dsimp only [μ]; field_simp [pos.ne',zN.ne']; ring
  refine ⟨changeT,mean,?_⟩
  rw [full _ ((T-μ)^2) (fun i => by rw [same])]
  have row i j : (S i j-μ)^2=(Δ i j)^2+2*(T-μ)*Δ i j+(T-μ)^2 := by rw [lin]; ring
  simp_rw [row,sum_add_distrib,←mul_sum,dx,dx2]; simp only [sum_const,card_univ,nsmul_eq_mul]
  change (_+_+N*(N*(T-μ)^2)-N*(T-μ)^2)/(N*(N-1))=_
  dsimp only [μ]; field_simp [pos.ne',zN.ne']; ring

end InformationTheory
