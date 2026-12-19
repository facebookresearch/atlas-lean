/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Equal products on the parity classes characterize the maximum-entropy completion.**
Fix all the one-bit deletion marginals of a strictly positive law on a positive-dimensional
cube. There is a unique completion maximizing entropy, even when competing completions
may have zeros. Its masses are positive and their product on the positive-parity class
equals their product on the negative-parity class. Relative to any feasible completion its
entropy gain is the KL divergence from that completion, using natural logs and zero terms
for cells of mass zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.29, p. 88, asks about marginal densities; Definition 10.49,
p. 320, gives finite entropy. The entropy maximizer with prescribed deletion marginals is proved
here. -/
theorem deletion_marginal_entropy_fit {n : ℕ} (hn : 0 < n) (p : BoolCube n → ℝ)
    (pos : ∀ x, 0 < p x) (mass : ∑ x, p x = 1) :
    let h := cubeChi n univ
    let P := univ.filter (fun x => h x=1); let N := univ.filter (fun x => h x= -1)
    let fit := fun q : BoolCube n → ℝ => (∀ x,0≤q x) ∧ (∑ x,q x)=1 ∧
      ∀ x i,q x+q (flipCoord x i)=p x+p (flipCoord x i)
    let H := fun (q : BoolCube n → ℝ) => -(∑ x,q x*log (q x))
    let K := fun (q b : BoolCube n → ℝ) => ∑ x,q x*log (q x/b x)
    ∃ b,fit b ∧ (∀ x,0<b x) ∧ (∏ x∈P,b x)=(∏ x∈N,b x) ∧ ∀ q,fit q →
      H b-H q=K q b ∧ H q≤H b ∧ (H q=H b ↔ q=b) ∧
      ((∏ x∈P,q x)=(∏ x∈N,q x) ↔ q=b) := by
  classical
  intro h P N fit H K
  let F := fun t (x : BoolCube n) => p x+t*h x
  let z : BoolCube n := fun _ => true
  have hz : h z=1 := by simp [z,h,cubeChi]
  have flip x i : h (flipCoord x i)= -h x := by simp only [h,cubeChi_flipCoord,mem_univ,ite_true]
  let i : Fin n := ⟨0,hn⟩; have neg : h (flipCoord z i)= -1 := by rw [flip,hz]
  have pn : P.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have nn : N.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,neg⟩⟩
  obtain ⟨a,ha,minA⟩ := exists_min_image P p pn; obtain ⟨b,hb,minB⟩ := exists_min_image N p nn
  have hp x (hx : x∈P) t : F t x=p x+t := by dsimp only [F]; rw [(mem_filter.mp hx).2,mul_one]
  have hm x (hx : x∈N) t : F t x=p x-t := by dsimp only [F]; rw [(mem_filter.mp hx).2]; ring
  have sign x : x∈P ∨ x∈N := by
    simpa [P,N,h] using cubeChi_eq_one_or_neg_one (univ : Finset (Fin n)) x
  have good t (ta : -p a<t) (tb : t<p b) x : 0<F t x := by
    rcases sign x with l|r
    · rw [hp _ l]; linarith only [ta,minA x l]
    · rw [hm _ r]; linarith only [tb,minB x r]
  let D := fun t => (∏ x∈P,F t x)-(∏ x∈N,F t x)
  have left : D (-p a)<0 := by
    dsimp only [D]; rw [prod_eq_zero ha (by rw [hp _ ha]; ring),zero_sub]; apply neg_neg_of_pos
    exact prod_pos (fun x hx => by rw [hm _ hx]; linarith only [pos a,pos x])
  have right : 0<D (p b) := by
    dsimp only [D]; rw [prod_eq_zero hb (by rw [hm _ hb]; ring),sub_zero]
    exact prod_pos (fun x hx => by rw [hp _ hx]; linarith only [pos b,pos x])
  have cont : Continuous D := by dsimp only [D,F]; fun_prop
  obtain ⟨t,ht,root⟩ := intermediate_value_Icc (show -p a≤p b by linarith only [pos a,pos b])
    cont.continuousOn (show (0:ℝ)∈Set.Icc (D (-p a)) (D (p b))
      from ⟨left.le,right.le⟩)
  have pt := good t (ht.1.lt_of_ne (fun eq => left.ne (eq ▸ root)))
    (ht.2.lt_of_ne (fun eq => right.ne' (eq ▸ root)))
  have bal := sub_eq_zero.mp root
  have zeros : (∑ x,h x)=0 := by
    rw [show h=cubeChi n univ from rfl,sum_cubeChi_eq_ite]
    simp [show (univ : Finset (Fin n))≠∅ from nonempty_iff_ne_empty.mp ⟨i,mem_univ _⟩]
  have ft : fit (F t) := by
    refine ⟨fun x => (pt x).le,?_,?_⟩
    · dsimp only [F]; simp_rw [sum_add_distrib,←mul_sum,zeros,mul_zero,add_zero,mass]
    · intro x j; dsimp only [F]; rw [flip]; ring
  have shape q (fq : fit q) : ∃ s : ℝ,q=F s := by
    let d := fun x => q x-p x
    have cf S (neq : S≠univ) : boolFourierCoeff n d S=0 := by
      obtain ⟨j,out⟩ : ∃ j,j∉S := by by_contra! all; exact neq (eq_univ_of_forall all)
      have anti : (fun x => d (flipCoord x j))=fun x => -d x := by
        funext x; dsimp [d]; linarith only [fq.2.2 x j]
      have e := boolFourierCoeff_comp_flipCoord d j S; rw [anti,ite_eq_right out] at e
      simp only [boolFourierCoeff_eq_expect,neg_mul,expect_neg_distrib] at e ⊢; linarith only [e]
    refine ⟨boolFourierCoeff n d univ,?_⟩; funext x
    have val := sum_boolFourierCoeff_mul_cubeChi d x
    rw [sum_eq_single univ (fun S _ neq => by rw [cf S neq,zero_mul]) (by simp)] at val
    change q x=p x+boolFourierCoeff n d univ*h x; change _=q x-p x at val; linarith only [val]
  have logsum : (∑ x,h x*log (F t x))=0 := by
    have e := congrArg log bal
    rw [log_prod (fun x _ => (pt x).ne'),log_prod (fun x _ => (pt x).ne')] at e
    have each x : h x*log (F t x)=(if h x=1 then log (F t x) else 0)-
        (if h x= -1 then log (F t x) else 0) := by
      rcases cubeChi_eq_one_or_neg_one (univ : Finset (Fin n)) x with l|r
      · change h x=1 at l; norm_num [l]
      · change h x= -1 at r; norm_num [r]
    simp_rw [each,sum_sub_distrib,←sum_filter]; exact sub_eq_zero.mpr e
  refine ⟨F t,ft,pt,bal,?_⟩; intro q fq; obtain ⟨s,qs⟩ := shape q fq
  have cross : (∑ x,q x*log (F t x))=∑ x,F t x*log (F t x) := by
    have e x : q x*log (F t x)=F t x*log (F t x)+(s-t)*(h x*log (F t x)) := by
      rw [qs]; dsimp only [F]; ring
    simp_rw [e,sum_add_distrib,←mul_sum,logsum,mul_zero,add_zero]
  have gap : H (F t)-H q=K q (F t) := by
    have e x : q x*log (q x/F t x)=q x*log (q x)-q x*log (F t x) := by
      by_cases z : q x=0; · simp [z]
      rw [log_div z (pt x).ne']; ring
    dsimp only [H,K]; simp_rw [e,sum_sub_distrib,cross]; ring
  let g := fun x => q x*log (q x/F t x)-(q x-F t x)
  have cell x : 0≤g x ∧ (g x=0 ↔ q x=F t x) := by
    have h := self_sub_one_le_mul_log (div_nonneg (fq.1 x) (pt x).le)
    have scale := mul_le_mul_of_nonneg_left h (pt x).le
    have cancel : F t x*(q x/F t x)=q x := by field_simp [(pt x).ne']
    simp only [mul_sub,mul_one,←mul_assoc,cancel] at scale; refine ⟨sub_nonneg.mpr scale,⟨?_,?_⟩⟩
    · intro eq; by_contra ne
      have h := self_sub_one_lt_mul_log (div_nonneg (fq.1 x) (pt x).le)
        (fun e => ne ((div_eq_one_iff_eq (pt x).ne').mp e))
      have st := mul_lt_mul_of_pos_left h (pt x)
      simp only [mul_sub,mul_one,←mul_assoc,cancel] at st
      exact st.ne (sub_eq_zero.mp eq).symm
    · intro eq; simp [g,eq,(pt x).ne']
  have sum : (∑ x,g x)=K q (F t) := by
    dsimp only [g,K]; simp_rw [sum_sub_distrib,fq.2.1,ft.2.1]; ring
  have g0 := sum_nonneg (s := univ) (fun x _ => (cell x).1); rw [sum,←gap] at g0
  refine ⟨gap,sub_nonneg.mp g0,⟨?_,fun e => e ▸ rfl⟩,⟨?_,fun e => e ▸ bal⟩⟩
  · intro eq; have zero : (∑ x,g x)=0 := by rw [sum,←gap,eq,sub_self]
    funext x; exact (cell x).2.mp ((sum_eq_zero_iff_of_nonneg (fun x _ => (cell x).1)).mp zero x
      (mem_univ _))
  · intro eq; rw [qs] at eq ⊢; suffices s=t by rw [this]
    by_contra ne; rcases lt_or_gt_of_ne ne with l|r
    · have a : (∏ x∈P,F s x)≤∏ x∈P,F t x :=
        prod_le_prod₀ (fun x _ => by rw [←qs]; exact fq.1 x)
          (fun x h => by rw [hp _ h,hp _ h]; linarith only [l])
      have b : (∏ x∈N,F t x)<∏ x∈N,F s x :=
        prod_lt_prod_of_nonempty₀ (fun x _ => pt x)
          (fun x h => by rw [hm _ h,hm _ h]; linarith only [l]) nn
      linarith only [eq,bal,a,b]
    · have a : (∏ x∈N,F s x)≤∏ x∈N,F t x :=
        prod_le_prod₀ (fun x _ => by rw [←qs]; exact fq.1 x)
          (fun x h => by rw [hm _ h,hm _ h]; linarith only [r])
      have b : (∏ x∈P,F t x)<∏ x∈P,F s x :=
        prod_lt_prod_of_nonempty₀ (fun x _ => pt x)
          (fun x h => by rw [hp _ h,hp _ h]; linarith only [r]) pn
      linarith only [eq,bal,a,b]

end BooleanCube
