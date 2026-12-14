/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Two invitation arms identify category masses and their common response odds lift.**
For each category the absolute invited-population shares responding in the two arms
are $0<a_i<b_i$, with total second-arm response below one. Population shares are common,
but baseline response chances may depend on category. The second arm multiplies their
odds by $1+1/t$. Exactly one positive $t$ and one population fit; the first-arm response
chance in each category is $a_i$ divided by its recovered population mass. The index $j$
may be any category with largest proportional response gain.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, expresses expectation under a cube density by
weighting the uniform law. Joint recovery of category frequencies and an unknown response odds
multiplier from absolute respondent masses is proved here. -/
theorem two_arm_response_odds_lift {I : Type*} [Fintype I] (a b : I → ℝ) (j : I)
    (ha : ∀ i, 0 < a i) (gain : ∀ i, a i < b i) (total : (∑ i, b i) < 1)
    (peak : ∀ i, (b i - a i) / a i ≤ (b j - a j) / a j) :
    let d := fun i => (b i-a i)/a i
    let pop := fun t i => b i/(1-t*d i)
    let valid := fun t => 0<t ∧ ∀ i,0<1-t*d i
    let fits := fun (t : ℝ) (p r : I → ℝ) => 0<t ∧ (∑ i,p i)=1 ∧ ∀ i,
      0<p i ∧ r i∈Set.Ioo 0 1 ∧ a i=p i*r i ∧ b i=p i*((1+t)*r i)/(t+r i)
    ∃ t,valid t ∧ (∑ i,pop t i)=1 ∧
      (∀ u,valid u → ((∑ i,pop u i)=1 ↔ u=t)) ∧ ∀ u p r,
        fits u p r ↔ u=t ∧ p=pop t ∧ r=fun i => a i/pop t i := by
  classical
  intro d pop valid fits
  have pd i : 0<d i := div_pos (sub_pos.mpr (gain i)) (ha i)
  have pb i := (ha i).trans (gain i)
  have cheap i : b i<1 := (single_le_sum (fun k _ => (pb k).le) (mem_univ i)).trans_lt total
  let hi := (1-b j)/d j; have ph : 0<hi := div_pos (sub_pos.mpr (cheap j)) (pd j)
  have endpt : hi*d j=1-b j := div_mul_cancel₀ _ (pd j).ne'
  let S := {x : ℝ | ∀ i,0<1-x*d i}
  have inside x (hx : x∈Icc 0 hi) : x∈S := by
    intro i; have v := mul_le_mul_of_nonneg_left (peak i) hx.1
    change x*d i≤x*d j at v
    linarith only [v,mul_le_mul_of_nonneg_right hx.2 (pd j).le,endpt,pb j]
  let f := fun x => ∑ i,pop x i
  have inc : StrictMonoOn f S := by
    intro x hx y hy lt; have strict i : pop x i<pop y i := div_lt_div_of_pos_left (pb i) (hy i)
      (sub_lt_sub_left (mul_lt_mul_of_pos_right lt (pd i)) _)
    exact sum_lt_sum (fun i _ => (strict i).le) ⟨j,mem_univ _,strict j⟩
  have ct : ContinuousOn f (Icc 0 hi) := by
    apply continuousOn_finsetSum; intro i _; exact continuousOn_const.div (by fun_prop)
      (fun x hx => (inside x hx i).ne')
  have low : f 0<1 := by simpa [f,pop] using total
  have upper : 1≤f hi := by
    have eq : pop hi j=1 := by dsimp only [pop]; rw [endpt]; field_simp [(pb j).ne']; ring
    rw [←eq]; exact single_le_sum (fun i _ => (div_pos (pb i) (inside hi ⟨ph.le,le_rfl⟩ i)).le)
      (mem_univ j)
  obtain ⟨t,ht,one⟩ := intermediate_value_Icc ph.le ct ⟨low.le,upper⟩
  have pt := ht.1.lt_of_ne (by rintro rfl; linarith only [one,low]); have st := inside t ht
  have unique u (vu : valid u) : f u=1 ↔ u=t := ⟨fun x => inc.injOn vu.2 st (x.trans one.symm),
    fun eq => eq ▸ one⟩
  refine ⟨t,⟨pt,st⟩,one,unique,fun u p r => ⟨?_,?_⟩⟩
  · rintro ⟨pu,unit,h⟩
    have mass i : p i*(1-u*d i)=b i := by
      obtain ⟨pp,rr,ar,br⟩ := h i
      have e := (eq_div_iff (add_pos pu rr.1).ne').mp br
      dsimp only [d]; field_simp [(ha i).ne']; rw [ar]
      linear_combination -p i*e
    have su : u∈S := fun i => pos_of_mul_pos_right ((mass i).trans_gt (pb i)) (h i).1.le
    have pops : p=pop u := funext (fun i => (eq_div_iff (su i).ne').mpr (mass i))
    have eq := (unique u ⟨pu,su⟩).mp (by change (∑ i,pop u i)=1; rw [←pops]; exact unit); subst u
    refine ⟨rfl,pops,funext fun i => ?_⟩; rw [←pops]; exact (eq_div_iff (h i).1.ne').mpr
      (by linarith only [(h i).2.2.1])
  · rintro ⟨ut,ptab,rtab⟩; subst u; subst p; subst r; refine ⟨pt,one,fun i => ?_⟩
    have pp : 0<pop t i := div_pos (pb i) (st i)
    have e : pop t i*(1-t*d i)=b i := div_mul_cancel₀ _ (st i).ne'
    have gt : b i<pop t i := by linarith only [e,mul_pos pp (mul_pos pt (pd i))]
    have pr := div_pos (ha i) pp
    refine ⟨pp,⟨pr,(div_lt_one pp).mpr ((gain i).trans gt)⟩,by field_simp [pp.ne'],?_⟩
    apply (eq_div_iff (add_pos pt pr).ne').mpr
    dsimp only [d] at e; field_simp [(ha i).ne'] at e; field_simp [pp.ne']; linear_combination -e

end MathlibExt.Probability
