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

private lemma halves {I : Type*} [Fintype I] (p q : I → ℝ) (eq : (∑ i, p i) = ∑ i, q i) :
    (∑ i,max (q i-p i) 0)=(∑ i,|q i-p i|)/2 ∧
    (∑ i,max (p i-q i) 0)=(∑ i,|q i-p i|)/2 := by
  have add i : max (q i-p i) 0+max (p i-q i) 0=|q i-p i| := by grind [abs_of_nonneg,abs_of_nonpos]
  have sub i : max (q i-p i) 0-max (p i-q i) 0=q i-p i := by grind
  have e := sum_congr (s₁ := univ) rfl (fun i _ => add i)
  have f := sum_congr (s₁ := univ) rfl (fun i _ => sub i)
  rw [sum_add_distrib] at e; rw [sum_sub_distrib,sum_sub_distrib,eq,sub_self] at f
  constructor <;> linarith only [e,f]

/-- **Largest posterior event probability in a total variation ball of priors.**
On a finite space take a prior and a strictly positive observation likelihood. Choose
an event atom with highest likelihood among event atoms. Allow a variation budget $e$
covered by donor mass outside the event: empty the outside atoms with likelihood above
a nonnegative cutoff, leave those below it untouched, and take any needed fraction at
the cutoff. Giving all this mass to the chosen event atom maximizes the updated event
probability over *all* priors within distance $e$, not only transfers of that form.
The attaining prior is at distance exactly $e$, measured as half the sum of absolute
atom changes; the rule also permits zero budget or removal of the entire complement.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about finite-law total variation. The
sharp posterior-event bound under a prior perturbation is proved here. -/
theorem posterior_variation_extremizer {I : Type*} [Fintype I] [DecidableEq I]
    (p l : I → ℝ) (pn : ∀ i, 0 ≤ p i) (unit : (∑ i, p i) = 1) (pos : ∀ i, 0 < l i)
    (E : Finset I) (j : I) (mem : j ∈ E) (best : ∀ i ∈ E, l i ≤ l j)
    (cut : ℝ) (nl : 0 ≤ cut) (d : I → ℝ) (cap : ∀ i, d i ∈ Set.Icc 0 (p i))
    (off : ∀ i ∈ E, d i = 0) (high : ∀ i ∉ E, cut < l i → d i = p i)
    (low : ∀ i ∉ E, l i < cut → d i = 0) :
    let e := ∑ i,d i
    let Q := fun i => p i-d i+(if i=j then e else 0)
    let N := fun w : I → ℝ => ∑ i∈E,w i*l i
    let Z := fun w : I → ℝ => ∑ i,w i*l i
    let TV := fun w : I → ℝ => (∑ i,|w i-p i|)/2
    (∀ i,0≤Q i) ∧ (∑ i,Q i)=1 ∧ TV Q=e ∧
      IsGreatest {u | ∃ w : I → ℝ,(∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ TV w≤e ∧ N w/Z w=u} (N Q/Z Q) := by
  classical
  intro e Q N Z TV
  have pe : 0≤e := sum_nonneg (fun i _ => (cap i).1)
  have nn i : 0≤Q i := by dsimp only [Q]; split_ifs <;> linarith only [(cap i).2,pe]
  have sum : (∑ i,Q i)=1 := by dsimp only [Q]; rw [sum_add_distrib,sum_sub_distrib]; simp [unit,e]
  have tv : TV Q=e := by
    have cell i : max (Q i-p i) 0=if i=j then e else 0 := by
      dsimp only [Q]; split_ifs with eq; · subst i; simp [off j mem,pe]
      rw [add_zero,sub_sub_cancel_left,max_eq_right (by linarith only [(cap i).1])]
    change (∑ i,|Q i-p i|)/2=e; rw [←(halves p Q (unit.trans sum.symm)).1]; simp_rw [cell]; simp
  let O := fun w : I → ℝ => ∑ i∈Eᶜ,w i*l i
  have split w : N w+O w=Z w := sum_add_sum_compl _ _
  have zp (w : I → ℝ) (nw : ∀ i,0≤w i) (sw : (∑ i,w i)=1) : 0<Z w := by
    obtain ⟨i,_,pi⟩ := (sum_pos_iff_of_nonneg (fun i _ => nw i)).mp (sw ▸ zero_lt_one)
    exact sum_pos' (fun k _ => mul_nonneg (nw _) (pos _).le) ⟨i,mem_univ _,mul_pos pi (pos _)⟩
  refine ⟨nn,sum,tv,⟨⟨Q,nn,sum,tv.le,rfl⟩,?_⟩⟩
  rintro _ ⟨w,nw,sw,dist,rfl⟩
  obtain ⟨adds,subs⟩ := halves p w (unit.trans sw.symm); change _=TV w at adds subs
  have boundN : N w≤N Q := by
    have q : N Q=N p+e*l j := by
      dsimp only [N,Q]; simp_rw [add_mul,ite_mul,zero_mul,sum_add_distrib]
      rw [sum_congr rfl (fun i hi => by rw [off i hi,sub_zero]),sum_ite_eq',ite_eq_left mem]
    rw [q]; apply sub_le_iff_le_add'.mp; dsimp only [N]; rw [←sum_sub_distrib]
    have each i (hi : i∈E) : w i*l i-p i*l i≤max (w i-p i) 0*l j := by
      rw [←sub_mul]; exact (mul_le_mul_of_nonneg_right (le_max_left ..) (pos _).le).trans
        (mul_le_mul_of_nonneg_left (best i hi) (le_max_right ..))
    apply (sum_le_sum each).trans; rw [←sum_mul]; apply mul_le_mul_of_nonneg_right _ (pos _).le
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right ..)).trans
    exact adds.le.trans dist
  have boundO : O Q≤O w := by
    let m := fun i => max (p i-w i) 0
    have cmp i : (if i∈E then 0 else Q i*l i-w i*l i)≤cut*(m i-d i) := by
      by_cases h : i∈E
      · rw [ite_eq_left h,off i h,sub_zero]; exact mul_nonneg nl (le_max_right ..)
      · have ne : i≠j := fun e => h (e ▸ mem); rw [ite_eq_right h]
        dsimp only [Q]; rw [ite_eq_right ne,add_zero]
        have l1 : p i-w i≤m i := le_max_left ..
        have l2 : m i≤p i := max_le (by linarith only [nw i]) (pn i)
        rcases lt_trichotomy (l i) cut with le|eq|gt
        · rw [low i h le,sub_zero,sub_zero,←sub_mul,mul_comm cut]
          exact (mul_le_mul_of_nonneg_right l1 (pos _).le).trans
            (mul_le_mul_of_nonneg_left le.le (le_max_right ..))
        · rw [eq]; nlinarith only [mul_le_mul_of_nonneg_left l1 nl]
        · rw [high i h gt,sub_self,zero_mul]
          have z := mul_le_mul_of_nonneg_right (sub_nonpos.mpr l2) (sub_nonneg.mpr gt.le)
          nlinarith only [z,mul_le_mul_of_nonneg_right l1 (pos i).le]
    have h := sum_le_sum (s := univ) (fun i _ => cmp i)
    rw [←mul_sum,sum_sub_distrib] at h; change _≤cut*((∑ i,m i)-e) at h
    have u : (∑ i,m i)≤e := subs.le.trans dist
    have k := h.trans (mul_nonpos_of_nonneg_of_nonpos nl (sub_nonpos.mpr u))
    dsimp only [O]; apply sub_nonpos.mp; rw [←sum_sub_distrib]
    have setEq : Eᶜ=univ.filter (fun i => i∉E) := by ext i; simp
    rw [setEq,sum_filter]; simpa only [ite_not] using k
  apply (div_le_div_iff₀ (zp w nw sw) (zp Q nn sum)).mpr; rw [←split,←split]
  have n : 0≤N w := sum_nonneg (fun i _ => mul_nonneg (nw _) (pos _).le)
  have o : 0≤O Q := sum_nonneg (fun i _ => mul_nonneg (nn _) (pos _).le)
  nlinarith only [mul_le_mul boundN boundO o (n.trans boundN)]

end MathlibExt.Probability
