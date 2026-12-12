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

/-- **Two noisy proxies identify a latent slope through their mixed fourth cumulants.**
Under a finite product law, let $S,U,V$ be centered, and let the two observations be
$X=S+U$ and $Y=bS+V$. Suppose $b\ne0$ and $E[S^4]-3E[S^2]^2\ne0$. From just the
joint distribution of the readings, the ratio of their $(2,2)$ and $(3,1)$ cumulants
recovers $b$. The cross covariance then recovers the signal variance, leaving both
individual error variances identified. No asymmetry of the latent law is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, asks for the variance of the square of a
degree-one Fourier function on the sign cube. Recovery of the slope and both error variances
from a single joint distribution of two noisy proxies is proved here. -/
theorem two_proxy_fourth_slope {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (p : I → ℝ) (q : J → ℝ) (r : K → ℝ) (s : I → ℝ) (u : J → ℝ) (v : K → ℝ)
    (ps : ∑ i, p i = 1) (qu : ∑ i, q i = 1) (rv : ∑ i, r i = 1) (cs : ∑ i, p i * s i = 0)
    (cu : ∑ i, q i * u i = 0) (cv : ∑ i, r i * v i = 0) (b : ℝ) (nb : b ≠ 0) :
    let S := fun (n : ℕ) => ∑ i,p i*(s i)^n; let U := fun (n : ℕ) => ∑ i,q i*(u i)^n
    let V := fun (n : ℕ) => ∑ i,r i*(v i)^n
    let M := fun (h k : ℕ) => ∑ i,∑ j,∑ l,p i*q j*r l*(s i+u j)^h*(b*s i+v l)^k
    let C := M 1 1; let XX := M 2 0; let YY := M 0 2
    let L := M 3 1-3*XX*C; let H := M 2 2-XX*YY-2*C^2
    S 4-3*(S 2)^2≠0 → L≠0 ∧ H/L=b ∧ C/(H/L)=S 2 ∧ XX-C/(H/L)=U 2 ∧
      YY-(H/L)*C=V 2 := by
  intro S U V M C XX YY L H nk
  let E := fun (f : I → J → K → ℝ) => ∑ i,∑ j,∑ l,p i*(q j*(r l*f i j l))
  have mult (a : I → ℝ) (d : J → ℝ) (e : K → ℝ) :
      E (fun i j l => a i*d j*e l)=(∑ i,p i*a i)*(∑ j,q j*d j)*(∑ l,r l*e l) := by
    dsimp only [E]; simp_rw [show ∀ i j l,r l*(a i*d j*e l)=(a i*d j)*(r l*e l) from
      fun i j l => by ring,←mul_sum]; simp_rw [mul_assoc (a _) (d _),←mul_assoc (q _) (a _),
      mul_comm (q _) (a _),mul_assoc (a _) (q _),←mul_sum]; simp_rw [←mul_assoc,←sum_mul]; ring
  let F := fun (a d e : ℕ) (i : I) (j : J) (l : K) => (s i)^a*(u j)^d*(v l)^e
  have prod (a d e : ℕ) : E (F a d e)=S a*U d*V e := mult _ _ _
  have add (f g : I → J → K → ℝ) : E (fun i j l => f i j l+g i j l)=E f+E g := by
    dsimp only [E]; simp_rw [mul_add,sum_add_distrib]
  have scale (k : ℝ) (f : I → J → K → ℝ) : E (fun i j l => k*f i j l)=k*E f := by
    dsimp only [E]; simp_rw [mul_left_comm (r _) k,←mul_sum,mul_left_comm (q _) k,←mul_sum,
      mul_left_comm (p _) k,←mul_sum]
  have ex (h k : ℕ) : M h k=E (fun i j l => (s i+u j)^h*(b*s i+v l)^k) := by
    dsimp only [M,E]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro l _; ring
  have moments : S 0=1 ∧ U 0=1 ∧ V 0=1 ∧ S 1=0 ∧ U 1=0 ∧ V 1=0 := by
    simp [S,U,V,ps,qu,rv,cs,cu,cv]
  obtain ⟨s0,u0,v0,s1,u1,v1⟩ := moments
  have m11 : M 1 1=b*S 2 := by
    rw [ex]
    have expand : (fun i j l => (s i+u j)^1*(b*s i+v l)^1)=fun i j l =>
        b*F 2 0 0 i j l+
          F 1 0 1 i j l+
          b*F 1 1 0 i j l+
          F 0 1 1 i j l := by
      funext i j l; dsimp only [F]; ring
    rw [expand]; simp only [add,scale,prod,s0,u0,v0,s1,u1,v1]; ring
  have m20 : M 2 0=S 2+U 2 := by
    rw [ex]
    have expand : (fun i j l => (s i+u j)^2*(b*s i+v l)^0)=fun i j l =>
        F 2 0 0 i j l+
          2*F 1 1 0 i j l+
          F 0 2 0 i j l := by
      funext i j l; dsimp only [F]; ring
    rw [expand]; simp only [add,scale,prod,s0,u0,v0,s1,u1]; ring
  have m02 : M 0 2=b^2*S 2+V 2 := by
    rw [ex]
    have expand : (fun i j l => (s i+u j)^0*(b*s i+v l)^2)=fun i j l =>
        b^2*F 2 0 0 i j l+
          2*b*F 1 0 1 i j l+
          F 0 0 2 i j l := by
      funext i j l; dsimp only [F]; ring
    rw [expand]; simp only [add,scale,prod,s0,u0,v0,s1,v1]; ring
  have m31 : M 3 1=b*S 4+3*b*S 2*U 2 := by
    rw [ex]
    have expand : (fun i j l => (s i+u j)^3*(b*s i+v l)^1)=fun i j l =>
        b*F 4 0 0 i j l+
          F 3 0 1 i j l+
          3*b*F 3 1 0 i j l+
          3*F 2 1 1 i j l+
          3*b*F 2 2 0 i j l+
          3*F 1 2 1 i j l+
          b*F 1 3 0 i j l+
          F 0 3 1 i j l := by
      funext i j l; dsimp only [F]; ring
    rw [expand]; simp only [add,scale,prod,s0,u0,v0,s1,u1,v1]; ring
  have m22 : M 2 2=b^2*S 4+S 2*V 2+b^2*S 2*U 2+U 2*V 2 := by
    rw [ex]
    have expand : (fun i j l => (s i+u j)^2*(b*s i+v l)^2)=fun i j l =>
        b^2*F 4 0 0 i j l+
          2*b*F 3 0 1 i j l+
          F 2 0 2 i j l+
          2*b^2*F 3 1 0 i j l+
          4*b*F 2 1 1 i j l+
          2*F 1 1 2 i j l+
          b^2*F 2 2 0 i j l+
          2*b*F 1 2 1 i j l+
          F 0 2 2 i j l := by
      funext i j l; dsimp only [F]; ring
    rw [expand]; simp only [add,scale,prod,s0,u0,v0,s1,u1,v1]; ring
  have lEq : L=b*(S 4-3*(S 2)^2) := by dsimp only [L,C,XX]; rw [m31,m20,m11]; ring
  have hEq : H=b^2*(S 4-3*(S 2)^2) := by dsimp only [H,C,XX,YY]; rw [m22,m20,m02,m11]; ring
  have nz : L≠0 := lEq ▸ mul_ne_zero nb nk
  have result : H/L=b := (div_eq_iff nz).mpr (by rw [hEq,lEq]; ring)
  refine ⟨nz,result,?_,?_,?_⟩ <;> rw [result] <;> dsimp only [XX,C,YY]
  · rw [m11]; field_simp
  · rw [m20,m11]; field_simp [nb]; ring
  · rw [m02,m11]; ring

end MathlibExt.Probability
