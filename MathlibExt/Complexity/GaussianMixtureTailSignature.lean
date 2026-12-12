/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Filter
open scoped BigOperators Topology

private noncomputable def bell (v m x : ℝ) := exp (-((x-m)^2)/(2*v))

private lemma tailRatio (v m u : ℝ) (hv : 0 < v) (lt : m < u) :
    Tendsto (fun x => bell v m x/bell v u x) atTop (𝓝 0) := by
  let a := (u-m)/v
  have ha : 0<a := div_pos (sub_pos.mpr lt) hv
  have lim : Tendsto (fun x : ℝ => -(a*x)+(u^2-m^2)/(2*v)) atTop atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
  apply (tendsto_exp_atBot.comp lim).congr; intro x; dsimp [a,bell]; rw [←exp_sub]; congr 1; ring

private lemma mixtureTail {I : Type*} [Fintype I] (w m : I → ℝ) (v u : ℝ) (hv : 0 < v)
    (top : ∀ i, m i ≤ u) : Tendsto (fun x => (∑ i,w i*bell v (m i) x)/bell v u x)
      atTop (𝓝 (∑ i,if m i=u then w i else 0)) := by
  simp_rw [sum_div]; apply tendsto_finsetSum; intro i _; by_cases e : m i=u
  · simp [e,bell]
  · simp only [e,ite_false]; simp_rw [mul_div_assoc]
    simpa using (tailRatio v (m i) u hv (lt_of_le_of_ne (top i) e)).const_mul (w i)

private lemma quadraticLimit (a b c L : ℝ)
    (limit : Tendsto (fun x : ℝ => a*x^2+b*x+c) atTop (𝓝 L)) : a=0 ∧ b=0 := by
  have nz : ∀ᶠ x : ℝ in atTop,x≠0 := (eventually_gt_atTop (0:ℝ)).mono fun _ h => h.ne'
  have h1 : Tendsto (fun x : ℝ => a+b*x⁻¹+c*x⁻¹*x⁻¹) atTop (𝓝 a) := by
    simpa [add_assoc] using (tendsto_const_nhds (x := a)).add
      (((tendsto_inv_atTop_zero.const_mul b).add
        ((tendsto_inv_atTop_zero.const_mul c).mul tendsto_inv_atTop_zero)))
  have same : (fun x : ℝ => a+b*x⁻¹+c*x⁻¹*x⁻¹)=ᶠ[atTop] fun x => (a*x^2+b*x+c)*x⁻¹*x⁻¹ := by
    filter_upwards [nz] with x h; field_simp
  have z := (limit.mul tendsto_inv_atTop_zero).mul tendsto_inv_atTop_zero
  have ea : a=0 := tendsto_nhds_unique h1 (by simpa using z.congr' same.symm)
  subst a; simp only [zero_mul,zero_add] at limit
  have same2 : (fun x : ℝ => b+c*x⁻¹)=ᶠ[atTop] fun x => (b*x+c)*x⁻¹ := by
    filter_upwards [nz] with x h; field_simp
  have h2 : Tendsto (fun x : ℝ => b+c*x⁻¹) atTop (𝓝 b) := by
    simpa using (tendsto_inv_atTop_zero.const_mul c).const_add b
  exact ⟨rfl,tendsto_nhds_unique h2
      (by simpa using (limit.mul tendsto_inv_atTop_zero).congr' same2.symm)⟩

/-- **A Gaussian mixture’s right tail identifies its common variance, top center and top weight.**
Use kernels $\exp(-(x-m)^2/(2v))$ with $v>0$ and positive weights on a nonempty finite list.
Centers may repeat. A mixture divided by the kernel at its largest center converges to the
sum of the weights there. Two mixtures have ratio tending to one at positive infinity exactly
when the two variances, the largest centers and the total weights at those centers agree.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the Gaussian density. The right-tail
comparison of finite positive mixtures with a common within-mixture variance and the
identification of variance, extreme center and extreme mass from asymptotic equivalence are
proved here. -/
theorem gaussian_mixture_tail_signature {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] (w m : I → ℝ) (z t : J → ℝ) (v s : ℝ) (hv : 0 < v) (hs : 0 < s)
    (hw : ∀ i, 0 < w i) (hz : ∀ j, 0 < z j) :
    let K := fun v m x : ℝ => exp (-((x-m)^2)/(2*v))
    let f := fun x => ∑ i,w i*K v (m i) x; let g := fun x => ∑ j,z j*K s (t j) x
    ∃ i : I, ∃ j : J, (∀ k,m k≤m i) ∧ (∀ l,t l≤t j) ∧
      let A := ∑ k,if m k=m i then w k else 0; let B := ∑ l,if t l=t j then z l else 0
      Tendsto (fun x => f x/K v (m i) x) atTop (𝓝 A) ∧
      (Tendsto (fun x => f x/g x) atTop (𝓝 1) ↔ v=s ∧ m i=t j ∧ A=B) := by
  classical
  intro K f g; obtain ⟨i,_,mi⟩ := exists_max_image univ m univ_nonempty
  obtain ⟨j,_,tj⟩ := exists_max_image univ t univ_nonempty
  refine ⟨i,j,fun k => mi k (mem_univ _),fun l => tj l (mem_univ _),?_⟩; intro A B
  have F := mixtureTail w m v (m i) hv (fun k => mi k (mem_univ _))
  have G := mixtureTail z t s (t j) hs (fun l => tj l (mem_univ _))
  have pa : 0<A := sum_pos' (fun k _ => by split_ifs <;> first | exact le_rfl | exact (hw k).le)
    ⟨i,mem_univ _,by simp [hw]⟩
  have pb : 0<B := sum_pos' (fun l _ => by split_ifs <;> first | exact le_rfl | exact (hz l).le)
    ⟨j,mem_univ _,by simp [hz]⟩
  change Tendsto (fun x => f x/K v (m i) x) atTop (𝓝 A) at F
  change Tendsto (fun x => g x/K s (t j) x) atTop (𝓝 B) at G
  have pg x : 0<g x := sum_pos (fun l _ => mul_pos (hz l) (exp_pos _)) univ_nonempty
  have pf x : 0<f x := sum_pos (fun k _ => mul_pos (hw k) (exp_pos _)) univ_nonempty
  refine ⟨F,⟨?_,?_⟩⟩
  · intro ratio; have limit := (ratio.mul G).div F pa.ne'
    have ker : Tendsto (fun x => K v (m i) x/K s (t j) x) atTop (𝓝 (B/A)) := by
      simpa only [one_mul] using limit.congr (fun x => by
        change ((f x/g x)*(g x/K s (t j) x))/(f x/K v (m i) x)=_
        field_simp [(pg x).ne',(pf x).ne',show K v (m i) x≠0 from (exp_pos _).ne',
          show K s (t j) x≠0 from (exp_pos _).ne'])
    have logs := ker.log (div_pos pb pa).ne'; dsimp only [K] at logs
    simp_rw [log_div (exp_ne_zero _) (exp_ne_zero _),log_exp] at logs
    let a := 1/(2*s)-1/(2*v); let b := m i/v-t j/s; let c := (t j)^2/(2*s)-(m i)^2/(2*v)
    have q := quadraticLimit a b c _ (logs.congr (fun x => by dsimp [a,b,c]; ring))
    have vs : v=s := by have e := q.1; dsimp [a] at e; field_simp [hs.ne',hv.ne'] at e; linarith
    have mt : m i=t j := by
      have e := q.2; dsimp [b] at e; rw [←vs,←sub_div] at e; field_simp at e; linarith
    have one : Tendsto (fun x => K v (m i) x/K s (t j) x) atTop (𝓝 1) := by simp [vs,mt,K]
    exact ⟨vs,mt,((div_eq_one_iff_eq pa.ne').mp (tendsto_nhds_unique ker one)).symm⟩
  · rintro ⟨vs,mt,ab⟩; have limit := F.div G pb.ne'; rw [ab,div_self pb.ne'] at limit
    exact limit.congr (fun x => by
      change (f x/K v (m i) x)/(g x/K s (t j) x)=_; rw [vs,mt]
      field_simp [show K s (t j) x≠0 from (exp_pos _).ne'])

end MathlibExt.Probability
