/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Two weighted collision readings calibrate unequal categorical cross-contamination.**
Two observed laws $x,y$ are mixtures of two latent laws, with their original order
preserved on the line between the laws. The latent endpoints have the form $x+h d$ and
$y-kd$, where $d=x-y$ and $h,k>0$ are unequal. The two contamination fractions are
$h/(1+h+k)$ and $k/(1+h+k)$. Besides the two marginals observe two weighted sums of
the collision probabilities from independent draws of the latent laws. If the indicated
two-by-two determinant is nonzero, these summaries decide feasibility and determine
both endpoints and both contamination distances. No pure anchor cell is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks about the collision probability of
independent draws from one cube law. Reconstruction of two differently contaminated categorical
sources from two weighted collision readings is proved here. -/
theorem asymmetric_collision_demixing {I : Type*} [Fintype I] (x y f g : I → ℝ)
    (mx : (∑ i, x i) = 1) (my : (∑ i, y i) = 1) (a b : ℝ) :
    let d := fun i => x i-y i
    let B := fun w : I → ℝ => ∑ i,w i*d i*y i; let C := fun w : I → ℝ => ∑ i,w i*d i^2
    let E := fun (w p q : I → ℝ) => ∑ i,w i*p i*q i
    let det := B f*C g-B g*C f; let e := a-E f x y; let z := b-E g x y
    let L := (e*C g-z*C f)/det; let V := (e*B g-z*B f)/det
    let K := (sqrt ((1+L)^2+4*V)-(1+L))/2; let H := K+L
    let P := fun i => x i+H*d i; let Q := fun i => y i-K*d i
    let fits := fun (h k : ℝ) (p q : I → ℝ) => 0<h ∧ 0<k ∧ h≠k ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧
      (∀ i,0≤p i ∧ 0≤q i ∧ p i=x i+h*d i ∧ q i=y i-k*d i) ∧ E f p q=a ∧ E g p q=b
    det≠0 → (((∃ h k p q,fits h k p q) ↔ 0<V ∧ 0<H ∧ 0<K ∧ H≠K ∧ ∀ i,0≤P i ∧ 0≤Q i) ∧
      ∀ h k p q,fits h k p q → h=H ∧ k=K ∧ p=P ∧ q=Q) := by
  classical
  intro d B C E det e z L V K H P Q fits nz
  have expand w h k : E w (fun i => x i+h*d i) (fun i => y i-k*d i)-E w x y=
      (h-k)*B w-k*(1+h)*C w := by
    dsimp only [E,B,C]; rw [←sum_sub_distrib,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro i _; dsimp only [d]; ring
  have solve h k p q (hit : fits h k p q) : L=h-k ∧ V=k*(1+h) := by
    obtain ⟨_,_,_,_,_,cell,af,bg⟩ := hit
    have pEq : p=fun i => x i+h*d i := funext fun i => (cell i).2.2.1
    have qEq : q=fun i => y i-k*d i := funext fun i => (cell i).2.2.2
    rw [pEq,qEq] at af bg; have t := expand f h k; have u := expand g h k
    rw [af] at t; rw [bg] at u; change e=_ at t; change z=_ at u
    constructor
    · apply (div_eq_iff nz).mpr; dsimp only [det]; linear_combination (C g)*t-(C f)*u
    · apply (div_eq_iff nz).mpr; dsimp only [det]; linear_combination (B g)*t-(B f)*u
  have extract h k p q (hit : fits h k p q) : h=H ∧ k=K ∧ p=P ∧ q=Q := by
    obtain ⟨u,v⟩ := solve h k p q hit
    have disc : (1+L)^2+4*V=(1+h+k)^2 := by rw [u,v]; ring
    have pk := hit.2.1; have ph := hit.1
    have kEq : K=k := by dsimp only [K]; rw [disc,sqrt_sq (by linarith),u]; ring
    have hEq : H=h := by dsimp only [H]; rw [kEq,u]; ring
    refine ⟨hEq.symm,kEq.symm,funext fun i => ?_,funext fun i => ?_⟩
    · dsimp only [P]; rw [hEq]; exact (hit.2.2.2.2.2.1 i).2.2.1
    · dsimp only [Q]; rw [kEq]; exact (hit.2.2.2.2.2.1 i).2.2.2
  refine ⟨⟨?_,?_⟩,extract⟩
  · rintro ⟨h,k,p,q,hit⟩; obtain ⟨u,v,w,t⟩ := extract h k p q hit
    obtain ⟨_,eq⟩ := solve _ _ _ _ hit; rw [←u,←v,←w,←t,eq]
    exact ⟨mul_pos hit.2.1 (by linarith only [hit.1]),hit.1,hit.2.1,hit.2.2.1,
      fun i => ⟨(hit.2.2.2.2.2.1 i).1,(hit.2.2.2.2.2.1 i).2.1⟩⟩
  · rintro ⟨pv,ph,pk,ne,nn⟩
    have sd : (∑ i,d i)=0 := by dsimp only [d]; rw [sum_sub_distrib,mx,my,sub_self]
    have mP : (∑ i,P i)=1 := by dsimp only [P]; rw [sum_add_distrib,←mul_sum,mx,sd]; ring
    have mQ : (∑ i,Q i)=1 := by dsimp only [Q]; rw [sum_sub_distrib,←mul_sum,my,sd]; ring
    have sq := sq_sqrt (show 0≤(1+L)^2+4*V by positivity)
    have v : K*(1+H)=V := by dsimp only [H,K]; nlinarith only [sq]
    have u : H-K=L := by dsimp only [H]; ring
    refine ⟨H,K,P,Q,ph,pk,ne,mP,mQ,fun i => ⟨(nn i).1,(nn i).2,rfl,rfl⟩,?_,?_⟩
    · have h := expand f H K; rw [u,v] at h; change E f P Q-E f x y=_ at h
      have lin : L*B f-V*C f=e := by dsimp only [L,V]; field_simp [nz]; dsimp only [det]; ring
      rw [lin] at h; dsimp only [e] at h; linarith only [h]
    · have h := expand g H K; rw [u,v] at h; change E g P Q-E g x y=_ at h
      have lin : L*B g-V*C g=z := by dsimp only [L,V]; field_simp [nz]; dsimp only [det]; ring
      rw [lin] at h; dsimp only [z] at h; linarith only [h]

end MathlibExt.Probability
