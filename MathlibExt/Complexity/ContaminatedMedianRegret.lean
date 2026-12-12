/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set
open scoped BigOperators

private lemma belowMin {f : ℝ → ℝ} {l h m x z : ℝ} (cv : ConvexOn ℝ (Icc l h) f)
    (hm : m ∈ Icc l h) (hx : x ∈ Icc l h) (xz : x ≤ z) (zm : z ≤ m)
    (best : ∀ u ∈ Icc l h, f m ≤ f u) : f z≤f x := by
  rcases eq_or_lt_of_le (xz.trans zm) with eq|lt
  · have e : x=z := by linarith
    rw [e]
  let a := (m-z)/(m-x); let b := (z-x)/(m-x)
  have pa : 0≤a := div_nonneg (sub_nonneg.mpr zm) (sub_nonneg.mpr lt.le)
  have pb : 0≤b := div_nonneg (sub_nonneg.mpr xz) (sub_nonneg.mpr lt.le)
  have one : a+b=1 := by dsimp only [a,b]; field_simp [(sub_pos.mpr lt).ne']; ring
  have v : a*x+b*m=z := by dsimp only [a,b]; field_simp [(sub_pos.mpr lt).ne']; ring
  have c := cv.2 hx hm pa pb one; simp only [smul_eq_mul,v] at c
  nlinarith only [c,mul_le_mul_of_nonneg_left (best x hx) pb,congrArg (fun t : ℝ => t*f x) one]

/-- **Minimax regret for absolute loss with an unknown contaminating point.**
Predict inside a nonempty closed interval. A fixed fraction $0<e<1$ of the outcome
law is replaced by a point anywhere in that interval; the nominal law is finite with
nonnegative weights (summing to one for the probability interpretation). Regret
compares with the best action knowing the point.
The worst regret at each action is attained by one of the two endpoints. With nominal
absolute risk $L$, minimize $A(t)=(1-e)L(t)+et$ and $B(t)=(1-e)L(t)-et$ on the interval,
at $a,b$ respectively. The action $(A(a)-B(b))/(2e)$ lies between $a,b$ and minimizes
worst regret. Every tying action has the same active tilted loss as this balancing point.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about discrepancies between finite laws.
The robust absolute-loss regret and a minimax action under replacement by an arbitrary point are
proved here. -/
theorem contaminated_median_regret {I : Type*} [Fintype I] (w y : I → ℝ) (pw : ∀ i, 0 ≤ w i)
    (l h e : ℝ) (lh : l ≤ h) (he : e ∈ Ioo (0 : ℝ) 1) :
    let L := fun t : ℝ => ∑ i,w i*|t-y i|
    let A := fun t => (1-e)*L t+e*t; let B := fun t => (1-e)*L t-e*t
    let risk := fun z t => (1-e)*L t+e*|t-z|
    ∃ a∈Icc l h,∃ b∈Icc l h,(∀ t∈Icc l h,A a≤A t ∧ B b≤B t) ∧
      let c := (A a-B b)/(2*e); let W := fun t => max (A t-A a) (B t-B b)
      c∈Icc a b ∧ c∈Icc l h ∧ (∀ t∈Icc l h,IsGreatest
        {v | ∃ u∈Icc l h,∃ z∈Icc l h,v=risk z t-risk z u} (W t)) ∧
      ∀ t∈Icc l h,W c≤W t ∧ (W t=W c ↔ (t≤c ∧ B t=B c) ∨ (c≤t ∧ A t=A c)) := by
  intro L A B risk
  have cont : Continuous L := by dsimp only [L]; fun_prop
  obtain ⟨a,ha,am⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lh)
    (show Continuous A by dsimp only [A]; fun_prop).continuousOn
  obtain ⟨b,hb,bm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lh)
    (show Continuous B by dsimp only [B]; fun_prop).continuousOn
  have bestA t (ht : t∈Icc l h) : A a≤A t := am ht
  have bestB t (ht : t∈Icc l h) : B b≤B t := bm ht
  refine ⟨a,ha,b,hb,fun t ht => ⟨bestA t ht,bestB t ht⟩,?_⟩; intro c W
  have id t : A t-B t=2*e*t := by dsimp only [A,B]; ring
  have den := mul_pos two_pos he.1; have eq : c*(2*e)=A a-B b := div_mul_cancel₀ _ den.ne'
  have ac : a≤c := (le_div_iff₀ den).mpr (by linarith only [id a,bestB a ha])
  have cb : c≤b := (div_le_iff₀ den).mpr (by linarith only [id b,bestA b hb])
  have hc : c∈Icc l h := ⟨ha.1.trans ac,cb.trans hb.2⟩
  have left t (le : t≤c) : W t=B t-B b :=
    max_eq_right (by linarith only [id t,eq,mul_le_mul_of_nonneg_left le den.le])
  have right t (le : c≤t) : W t=A t-A a :=
    max_eq_left (by linarith only [id t,eq,mul_le_mul_of_nonneg_left le den.le])
  have ta t u (ht : t∈Icc l h) (hu : u∈Icc l h) : risk l t-risk l u=A t-A u := by
    dsimp only [risk,A]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr hu.1)]; ring
  have tb t u (ht : t∈Icc l h) (hu : u∈Icc l h) : risk h t-risk h u=B t-B u := by
    dsimp only [risk,B]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr hu.2)]; ring
  have conv : ConvexOn ℝ (Icc l h) L := by
    refine ⟨convex_Icc ..,?_⟩; intro x hx z hz α β pα pβ sm
    simp only [smul_eq_mul]; dsimp only [L]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _; have v : α*x+β*z-y i=α*(x-y i)+β*(z-y i) := by
      linear_combination y i*sm
    rw [v]; have q := abs_add_le (α*(x-y i)) (β*(z-y i))
    rw [abs_mul,abs_mul,abs_of_nonneg pα,abs_of_nonneg pβ] at q
    nlinarith only [mul_le_mul_of_nonneg_left q (pw i)]
  have cc (f : ℝ → ℝ) (v : ℝ) (defn : ∀ t,f t=(1-e)*L t+v*t) : ConvexOn ℝ (Icc l h) f := by
    refine ⟨convex_Icc ..,?_⟩; intro x hx z hz α β pα pβ sm
    have q := conv.2 hx hz pα pβ sm; simp only [smul_eq_mul] at q ⊢; simp_rw [defn]
    nlinarith only [mul_le_mul_of_nonneg_left q (sub_pos.mpr he.2).le]
  have ca := cc A e (fun _ => rfl); have cb' := cc B (-e) (fun t => by dsimp only [B]; ring)
  refine ⟨⟨ac,cb⟩,hc,?_,?_⟩
  · intro t ht; constructor
    · rcases le_total t c with s|s
      · exact ⟨b,hb,h,right_mem_Icc.mpr lh,by rw [left _ s,tb _ _ ht hb]⟩
      · exact ⟨a,ha,l,left_mem_Icc.mpr lh,by rw [right _ s,ta _ _ ht ha]⟩
    · rintro v ⟨u,hu,z,_,rfl⟩; have bd : |t-z|-|u-z|≤|t-u| := by
        have q := abs_add_le (t-u) (u-z); rw [sub_add_sub_cancel] at q; linarith only [q]
      rcases le_total t u with s|s
      · rw [abs_of_nonpos (sub_nonpos.mpr s)] at bd
        apply le_trans _ (le_max_right .. : B t-B b≤W t)
        dsimp only [risk,B]; nlinarith only [mul_le_mul_of_nonneg_left bd he.1.le,bestB u hu]
      · rw [abs_of_nonneg (sub_nonneg.mpr s)] at bd
        apply le_trans _ (le_max_left .. : A t-A a≤W t)
        dsimp only [risk,A]; nlinarith only [mul_le_mul_of_nonneg_left bd he.1.le,bestA u hu]
  · intro t ht; rcases le_total t c with s|s
    · rw [left _ s,left _ le_rfl]; have le := belowMin cb' hb ht s cb bestB
      exact ⟨sub_le_sub_right le _,⟨fun h => Or.inl ⟨s,sub_left_inj.mp h⟩,fun h => by
        rcases h with h|h; · rw [h.2]
        rw [le_antisymm s h.1]⟩⟩
    · have cv : ConvexOn ℝ (Icc (-h) (-l)) (fun t => A (-t)) := by
        refine ⟨convex_Icc ..,?_⟩; intro x hx z hz α β pα pβ sm
        have step := ca.2 (x := -x) (y := -z) ⟨by linarith [hx.2],by linarith [hx.1]⟩
          ⟨by linarith [hz.2],by linarith [hz.1]⟩ pα pβ sm
        simpa only [smul_eq_mul,mul_neg,neg_add_rev,neg_neg,add_comm (-(α*x))] using step
      have le := belowMin cv (m := -a) (x := -t) (z := -c) ⟨by linarith [ha.2],by linarith [ha.1]⟩
        ⟨by linarith [ht.2],by linarith [ht.1]⟩
        (neg_le_neg s) (neg_le_neg ac)
        (fun u hu => by simpa using bestA (-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩)
      simp only [neg_neg] at le; rw [right _ s,right _ le_rfl]
      exact ⟨sub_le_sub_right le _,⟨fun h => Or.inr ⟨s,sub_left_inj.mp h⟩,fun h => by
        rcases h with h|h; · rw [le_antisymm h.1 s]
        rw [h.2]⟩⟩

end MathlibExt.Probability
