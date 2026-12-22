/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **An unbiased squared difference of two binomial risks has a parity-dependent floor.**
Take two independent groups of the same size $N\ge2$. Subtract both estimated sampling
variances from the squared difference of their observed proportions. The result is unbiased
for the squared population difference. Its smallest table value is $-1/[2(N-1)]$ for even
sizes and $-(N+1)/(2N^2)$ for odd sizes. It is attained only by equal counts at a nearest
integer to half the group size. Clipping the estimate at zero strictly reduces squared loss
on every table where the correction is negative, for every pair of true risks.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (squared loss for a Bernoulli parameter).
Proved here: unbiased two-group contrast, sharp integer floors and equality cases.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem replicate_risk_gap_floor (N : ℕ) (hn : 2 ≤ N) :
    let n : ℝ := N
    let U := fun x y : ℝ => ((x-y)/n)^2-(x*(n-x)+y*(n-y))/(n^2*(n-1))
    (∀ {ι : Type} [Fintype ι] (w x y : ι → ℝ) (p q : ℝ),
      (∑ i,w i*x i)=n*p → (∑ i,w i*y i)=n*q →
      (∑ i,w i*x i^2)=n*p+n*(n-1)*p^2 → (∑ i,w i*y i^2)=n*q+n*(n-1)*q^2 →
      (∑ i,w i*(x i*y i))=n^2*p*q → (∑ i,w i*U (x i) (y i))=(p-q)^2) ∧
      (∀ k : ℕ,N=2*k → ∀ i j : ℤ,-1/(2*(n-1))≤U i j ∧
        (U i j= -1/(2*(n-1)) ↔ i=k ∧ j=k)) ∧
      (∀ k : ℕ,N=2*k+1 → ∀ i j : ℤ,-(n+1)/(2*n^2)≤U i j ∧
        (U i j= -(n+1)/(2*n^2) ↔ i=j ∧ (i=k ∨ i=k+1))) ∧
      ∀ x y p q : ℝ,U x y<0 → (max 0 (U x y)-(p-q)^2)^2<(U x y-(p-q)^2)^2 := by
  intro n U; have nl : (2:ℝ)≤n := by dsimp only [n]; exact_mod_cast hn
  have np : 0<n := by linarith
  have one : 0<n-1 := by linarith
  let den := n^2*(n-1); have dp : 0<den := mul_pos (sq_pos_of_pos np) one
  have scaled x y : U x y*den=n*(x^2+y^2)-2*(n-1)*(x*y)-n*(x+y) := by
    dsimp only [U,den]; field_simp; ring
  have energy x y : (U x y+1/(2*(n-1)))*den=
      (n-1)*(x-y)^2+(x-n/2)^2+(y-n/2)^2 := by
    rw [add_mul,scaled]; dsimp only [den]; field_simp; ring
  refine ⟨?_,?_,?_,?_⟩
  · intro ι _ w x y p q ex ey xx yy xy
    apply (mul_left_inj' dp.ne').mp; rw [sum_mul]
    have row i : w i*U (x i) (y i)*den=n*(w i*x i^2+w i*y i^2)-
        2*(n-1)*(w i*(x i*y i))-n*(w i*x i+w i*y i) := by rw [mul_assoc,scaled]; ring
    simp_rw [row,sum_sub_distrib,←mul_sum,sum_add_distrib,ex,ey,xx,yy,xy]; dsimp only [den]; ring
  · intro k eq i j; have nk : n=2*(k:ℝ) := by dsimp only [n]; exact_mod_cast eq
    have e := energy i j; have c : n/2=(k:ℝ) := by linarith only [nk]
    rw [c] at e
    have nn := mul_nonneg one.le (sq_nonneg ((i:ℝ)-j))
    have lower : 0≤(U i j+1/(2*(n-1)))*den := by
      nlinarith only [e,nn,sq_nonneg ((i:ℝ)-k),sq_nonneg ((j:ℝ)-k)]
    have l := (mul_nonneg_iff_of_pos_right dp).mp lower
    refine ⟨by rw [neg_div]; linarith only [l],⟨?_,?_⟩⟩
    · intro z; rw [z,show -1/(2*(n-1))+1/(2*(n-1))=0 by ring,zero_mul] at e
      have x : (i:ℝ)=k := by nlinarith only [e,nn,sq_nonneg ((j:ℝ)-k)]
      have y : (j:ℝ)=k := by nlinarith only [e,nn,sq_nonneg ((i:ℝ)-k)]
      exact ⟨by exact_mod_cast x,by exact_mod_cast y⟩
    · rintro ⟨rfl,rfl⟩; push_cast at e ⊢
      have z := (mul_eq_zero.mp (e.trans (by ring))).resolve_right dp.ne'
      rw [neg_div]; linarith only [z]
  · intro k eq i j; have nk : n=2*(k:ℝ)+1 := by dsimp only [n]; exact_mod_cast eq
    have integer (z : ℤ) : 0≤((z:ℝ)-k)*((z:ℝ)-k-1) := by
      by_cases le : z≤(k:ℤ)
      · have rr : (z:ℝ)≤k := by exact_mod_cast le
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have rr : (k:ℝ)+1≤z := by exact_mod_cast (show (k:ℤ)+1≤z by omega)
        exact mul_nonneg (by linarith) (by linarith)
    have e : (U i j+(n+1)/(2*n^2))*den=(n-1)*((i:ℝ)-j)^2+
        ((i:ℝ)-k)*((i:ℝ)-k-1)+((j:ℝ)-k)*((j:ℝ)-k-1) := by
      rw [add_mul,scaled]; dsimp only [den]; field_simp; rw [nk]; ring
    have nn := mul_nonneg one.le (sq_nonneg ((i:ℝ)-j))
    have l := (mul_nonneg_iff_of_pos_right dp).mp (show 0≤(U i j+(n+1)/(2*n^2))*den by
      linarith only [e,nn,integer i,integer j])
    refine ⟨by rw [neg_div]; linarith only [l],⟨?_,?_⟩⟩
    · intro z; have zero : U i j+(n+1)/(2*n^2)=0 := by rw [z]; ring
      rw [zero,zero_mul] at e
      have q : (n-1)*((i:ℝ)-j)^2=0 := by linarith only [e,nn,integer i,integer j]
      have x := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp q).resolve_left one.ne'))
      have pair : i=j := by exact_mod_cast x
      have root : ((i:ℝ)-k)*((i:ℝ)-k-1)=0 := by linarith only [e,nn,integer i,integer j]
      refine ⟨pair,?_⟩; rcases mul_eq_zero.mp root with r|r
      · exact Or.inl (by exact_mod_cast sub_eq_zero.mp r)
      · exact Or.inr (by exact_mod_cast (show (i:ℝ)=(k:ℝ)+1 by linarith only [r]))
    · rintro ⟨rfl,r|r⟩ <;> rw [r] at e ⊢ <;> push_cast at e ⊢ <;>
        have z := (mul_eq_zero.mp (e.trans (by ring))).resolve_right dp.ne' <;>
        rw [neg_div] <;> linarith only [z]
  · intro x y p q h; rw [max_eq_left h.le]; nlinarith only [sq_pos_of_neg h,
      mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg (p-q))]

end InformationTheory
