/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Deleting any one cube bit leaves precisely one parity direction undetermined.**
For a positive-dimensional cube take a nonnegative mean-one density. All densities with
its same coordinate-deletion marginals differ by a multiple of the full parity. The scalar
ranges from minus the smallest starting density on the positive-parity class to the smallest
on the negative-parity class, endpoints included. Every test expectation varies affinely on
that interval, with slope its full-parity coefficient. Thus proper marginals can identify a
law uniquely even with zeros, precisely when both parity classes contain a zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.24, p. 49, gives the coordinate averaging operator. The
exact feasible interval of all nonnegative densities agreeing on every one-coordinate deletion
marginal, its endpoint witnesses and the interval for a further test expectation are proved
here. -/
theorem cube_deletion_marginal_interval {n : ℕ} (hn : 0 < n) (p : BoolCube n → ℝ)
    (nn : ∀ x, 0 ≤ p x) (mass : (𝔼 x, p x) = 1) :
    let h := cubeChi n univ
    let F := fun t x => p x+t*h x
    let ok := fun q : BoolCube n → ℝ => (∀ x,0≤q x) ∧ (𝔼 x,q x)=1 ∧
      ∀ x i,q x+q (flipCoord x i)=p x+p (flipCoord x i)
    ∃ a b : BoolCube n, h a=1 ∧ h b= -1 ∧
      (∀ q,ok q ↔ ∃ t∈Set.Icc (-p a) (p b),q=F t) ∧
      (∀ g : BoolCube n → ℝ,{v : ℝ | ∃ q,ok q ∧ (𝔼 x,q x*g x)=v}=
        (fun t => (𝔼 x,p x*g x)+t*boolFourierCoeff n g univ) '' Set.Icc (-p a) (p b)) ∧
      ((∀ q,ok q → q=p) ↔ p a=0 ∧ p b=0) := by
  classical
  intro h F ok
  let z : BoolCube n := fun _ => true
  have hz : h z=1 := by simp [z,h,cubeChi]
  have flip x i : h (flipCoord x i)= -h x := by simp only [h,cubeChi_flipCoord,mem_univ,ite_true]
  let i : Fin n := ⟨0,hn⟩
  have neg : h (flipCoord z i)= -1 := by rw [flip,hz]
  obtain ⟨a,ha,minA⟩ := exists_min_image (univ.filter fun x => h x=1) p ⟨z,by simp [hz]⟩
  obtain ⟨b,hb,minB⟩ := exists_min_image (univ.filter fun x => h x= -1) p
    ⟨flipCoord z i,by simp [neg]⟩
  have pa := (mem_filter.mp ha).2; have pb := (mem_filter.mp hb).2
  have nonempty : (univ : Finset (Fin n))≠∅ := nonempty_iff_ne_empty.mp ⟨i,mem_univ _⟩
  have avg : (𝔼 x,h x)=0 := by
    rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite,ite_eq_right nonempty,zero_div]
  have shape q (fit : ok q) : q=F (boolFourierCoeff n (fun x => q x-p x) univ) := by
    let d := fun x => q x-p x
    have cf S (neq : S≠univ) : boolFourierCoeff n d S=0 := by
      obtain ⟨j,out⟩ : ∃ j,j∉S := by by_contra! all; exact neq (eq_univ_of_forall all)
      have anti : (fun x => d (flipCoord x j))=fun x => -d x := by
        funext x; dsimp [d]; linarith only [fit.2.2 x j]
      have e := boolFourierCoeff_comp_flipCoord d j S; rw [anti,ite_eq_right out] at e
      simp only [boolFourierCoeff_eq_expect,neg_mul,expect_neg_distrib] at e ⊢; linarith only [e]
    funext x; have val := sum_boolFourierCoeff_mul_cubeChi d x
    rw [sum_eq_single univ (fun S _ neq => by rw [cf S neq,zero_mul]) (by simp)] at val
    change q x=p x+boolFourierCoeff n d univ*h x; change _=q x-p x at val; linarith only [val]
  have fits t : ok (F t) ↔ t∈Set.Icc (-p a) (p b) := by
    constructor
    · intro v; have x := v.1 a; have y := v.1 b
      dsimp only [F] at x y; rw [pa,mul_one] at x; rw [pb,mul_neg_one] at y
      exact ⟨by linarith,by linarith⟩
    · intro bound; refine ⟨?_,?_,?_⟩
      · intro x; rcases cubeChi_eq_one_or_neg_one (univ : Finset (Fin n)) x with e|e
        · change h x=1 at e; change 0≤p x+t*h x; rw [e,mul_one]
          linarith only [bound.1,minA x (mem_filter.mpr ⟨mem_univ _,e⟩)]
        · change h x= -1 at e; change 0≤p x+t*h x; rw [e,mul_neg_one]
          linarith only [bound.2,minB x (mem_filter.mpr ⟨mem_univ _,e⟩)]
      · dsimp only [F]; rw [expect_add_distrib,←mul_expect,avg,mul_zero,add_zero,mass]
      · intro x j; dsimp only [F]; rw [flip]; ring
  have all q : ok q ↔ ∃ t∈Set.Icc (-p a) (p b),q=F t := by
    constructor
    · intro fit; have e := shape q fit; exact ⟨_,(fits _).mp (e ▸ fit),e⟩
    · rintro ⟨t,bt,rfl⟩; exact (fits t).mpr bt
  refine ⟨a,b,pa,pb,all,?_,?_⟩
  · intro g; have score t : (𝔼 x,F t x*g x)=(𝔼 x,p x*g x)+t*boolFourierCoeff n g univ := by
      simp only [F,add_mul,expect_add_distrib,mul_assoc,←mul_expect,boolFourierCoeff_eq_expect]
      congr 2; apply expect_congr rfl; intro x _; exact mul_comm ..
    ext v; constructor
    · rintro ⟨q,hq,rfl⟩; obtain ⟨t,bt,rfl⟩ := (all q).mp hq; exact ⟨t,bt,(score t).symm⟩
    · rintro ⟨t,bt,rfl⟩; exact ⟨_,(fits t).mpr bt,score t⟩
  · constructor
    · intro uniq; have negle : -p a≤p b := by linarith only [nn a,nn b]
      have first := congrFun (uniq _ ((fits _).mpr ⟨le_rfl,negle⟩)) a
      have last := congrFun (uniq _ ((fits _).mpr ⟨negle,le_rfl⟩)) a
      simp only [F,pa,mul_one] at first last; exact ⟨by linarith,by linarith⟩
    · rintro ⟨za,zb⟩ q hq; obtain ⟨t,bt,rfl⟩ := (all q).mp hq
      rw [za,zb,neg_zero,Set.Icc_self,Set.mem_singleton_iff] at bt; simp [F,bt]

end BooleanCube
