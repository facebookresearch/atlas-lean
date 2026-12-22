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
open Set Finset
open scoped BigOperators

/-- **One least-reported name distinguishes an entire ray of independent activation laws.**
On a finite set take a strictly positive normalized nonuniform histogram $y$. Keep runs with at
most one missing site, reporting the missing site or a uniformly chosen site if none is missing.
Each site independently fails with strictly positive finite failure odds. Fix any name $h$ of
minimum reported mass, with at least one strictly larger mass. A second survey keeps exactly one
active site and reports only the share of $h$. Write $k$ for the number of names tied at $h$.
The possible second shares form the open interval from $1/\sum_i(y_h/y_i)$ to $1/k$.
Each value in it gives just one strictly positive failure-odds array realizing both surveys.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent draws on a finite space
with positive masses. The near-full versus singleton-cohort calibration is proved here. -/
theorem deletion_cohort_singleton_monotonicity {I : Type} [Fintype I]
    (y : I → ℝ) (h : I) (pos : ∀ i, 0 < y i) (unit : ∑ i, y i = 1)
    (lo : ∀ i, y h ≤ y i) (skew : ∃ j, y h < y j) :
    let n : ℝ := Fintype.card I
    let near := fun (x : I → ℝ) i => (x i+1/n)/(1+∑ j,x j)
    let one := fun (x : I → ℝ) => 1/(∑ j,x h/x j)
    let l := 1/(∑ j,y h/y j); let u := 1/((univ.filter (fun j => y j=y h)).card : ℝ)
    ∀ v : ℝ,(v∈Ioo l u ↔ ∃! x : I → ℝ,(∀ i,0<x i) ∧ near x=y ∧ one x=v) ∧
      ((∃ x : I → ℝ,(∀ i,0<x i) ∧ near x=y ∧ one x=v) → v∈Ioo l u) := by
  classical
  intro n near one l u
  have pn : 0<n := by dsimp only [n]; exact_mod_cast (Fintype.card_pos_iff.mpr ⟨h⟩)
  let R := fun i => y i/y h; let a := fun i => R i-1
  have Rh : R h=1 := div_self (pos h).ne'
  have re i : R i*y h=y i := div_mul_cancel₀ _ (pos h).ne'
  have ge i : 0≤a i := sub_nonneg.mpr ((one_le_div (pos h)).mpr (lo i))
  have eq i : a i=0 ↔ y i=y h := by dsimp only [a,R]; rw [sub_eq_zero,div_eq_one_iff_eq (pos h).ne']
  let term := fun i (z : ℝ) => if a i=0 then 1 else z/(a i+z)
  let S := fun z : ℝ => ∑ i,term i z
  have h1 z : term h z=1 := by simp [term,a,Rh]
  have spos z (hz : z∈Icc (0:ℝ) 1) : 0<S z := by
    apply lt_of_lt_of_le zero_lt_one; rw [←h1 z]; apply single_le_sum (s := univ) _ (mem_univ h)
    intro i _; dsimp only [term]; split_ifs; · norm_num
    exact div_nonneg hz.1 (add_nonneg (ge i) hz.1)
  have cont : ContinuousOn S (Icc (0:ℝ) 1) := by
    apply continuousOn_finsetSum; intro i _; dsimp only [term]; split_ifs with e
    · exact continuousOn_const
    · exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun z hz =>
        (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (ge i) (Ne.symm e)) hz.1).ne'
  have mono : StrictMonoOn S (Icc (0:ℝ) 1) := by
    intro z hz w hw lt; apply sum_lt_sum
    · intro i _; dsimp only [term]; split_ifs with e; · exact le_rfl
      have pa := lt_of_le_of_ne (ge i) (Ne.symm e)
      apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg pa hz.1)
        (add_pos_of_pos_of_nonneg pa hw.1)).mpr
      nlinarith only [mul_pos pa (sub_pos.mpr lt)]
    · obtain ⟨j,jh⟩ := skew; refine ⟨j,mem_univ _,?_⟩
      have pa : 0<a j := sub_pos.mpr ((one_lt_div (pos h)).mpr jh)
      dsimp only [term]; simp only [ite_eq_right pa.ne']; apply (div_lt_div_iff₀
        (add_pos_of_pos_of_nonneg pa hz.1) (add_pos_of_pos_of_nonneg pa hw.1)).mpr
      nlinarith only [mul_pos pa (sub_pos.mpr lt)]
  have end0 : 1/S 0=u := by simp [S,term,eq,u,Finset.sum_boole]
  have end1 : 1/S 1=l := by
    dsimp only [S,l]; congr 1; apply sum_congr rfl; intro i _
    dsimp only [term]; split_ifs with h
    · rw [(eq _).mp h,div_self (pos _).ne']
    · dsimp only [a,R]; rw [sub_add_cancel,one_div_div]
  let X := fun (z : ℝ) i => (a i+z)/(n*(1-z))
  have repr z (hz : z∈Ioo (0:ℝ) 1) : (∀ i,0<X z i) ∧ near (X z)=y ∧ one (X z)=1/S z := by
    have den := mul_pos pn (sub_pos.mpr hz.2)
    have pp i : 0<X z i := div_pos (add_pos_of_nonneg_of_pos (ge _) hz.1) den
    have cell i : (X z i+1/n)*(n*(1-z)*y h)=y i := by
      dsimp only [X,a]; have q := div_mul_cancel₀ (R i-1+z) den.ne'
      have pn' := div_mul_cancel₀ (1:ℝ) pn.ne'; linear_combination y h*q+(1-z)*y h*pn'+re i
    have total := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => cell i)
    rw [←sum_mul,sum_add_distrib,unit] at total
    have cnt : (∑ _ : I,1/n)=1 := by simp [n,div_eq_mul_inv,pn.ne']
    rw [cnt,add_comm (∑ i,X z i)] at total
    have pnrm : 0<1+∑ i,X z i := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ =>
      (pp i).le)
    refine ⟨pp,funext fun i => (div_eq_iff pnrm.ne').mpr ?_,?_⟩
    · have d := cell i; linear_combination (1+∑ j,X z j)*d-(X z i+1/n)*total
    · dsimp only [one,S]; congr 1; apply sum_congr rfl; intro i _
      have rh : a h=0 := (eq h).mpr rfl
      dsimp only [X,term]; rw [rh,zero_add,div_div_div_cancel_right₀ den.ne']; split_ifs with q
      · rw [q,zero_add,div_self hz.1.ne']
      · rfl
  have back x (pp : ∀ i,0<x i) (e : near x=y) : ∃ z∈Ioo (0:ℝ) 1,x=X z := by
    let k := n*x h; have pk : 0<k := mul_pos pn (pp h); let z := k/(1+k)
    have dz := add_pos zero_lt_one pk
    have hz : z∈Ioo (0:ℝ) 1 := ⟨div_pos pk dz,(div_lt_one dz).mpr (by linarith only [pk])⟩
    have ce := div_mul_cancel₀ k dz.ne'; change z*(1+k)=k at ce
    have dn : 0<1+∑ j,x j := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (pp i).le)
    have fx i := (div_eq_iff dn.ne').mp (congrFun e i)
    refine ⟨z,hz,funext fun i => (eq_div_iff (mul_pos pn (sub_pos.mpr hz.2)).ne').mpr ?_⟩
    have rel : n*x i+1=R i*(1+k) := by
      dsimp only [k]; have cn : 1/n*n=1 := div_mul_cancel₀ _ pn.ne'
      linear_combination n*(fx i)-R i*n*(fx h)-n*(1+∑ j,x j)*(re i)-(1-R i)*cn
    dsimp only [a]; linear_combination (1-z)*rel-R i*ce
  let f := fun z : ℝ => 1/S z
  have fc : ContinuousOn f (Icc (0:ℝ) 1) := continuousOn_const.div cont fun z hz => (spos z hz).ne'
  have anti : StrictAntiOn f (Icc (0:ℝ) 1) := fun z hz w hw lt => one_div_lt_one_div_of_lt
    (spos _ hz) (mono hz hw lt)
  have inside z (hz : z∈Ioo (0:ℝ) 1) : f z∈Ioo l u := by
    rw [←end1,←end0]
    have e : z∈Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
    exact ⟨anti e ⟨zero_le_one,le_rfl⟩ hz.2,anti ⟨le_rfl,zero_le_one⟩ e hz.1⟩
  intro v; have loc x (h : (∀ i,0<x i) ∧ near x=y ∧ one x=v) : ∃ z∈Ioo (0:ℝ) 1,x=X z ∧ f z=v := by
    obtain ⟨z,hz,rfl⟩ := back x h.1 h.2.1; exact ⟨z,hz,rfl,(repr _ hz).2.2.symm.trans h.2.2⟩
  have necessary : (∃ x,(∀ i,0<x i) ∧ near x=y ∧ one x=v) → v∈Ioo l u := by
    rintro ⟨x,h⟩; obtain ⟨z,hz,_,rfl⟩ := loc _ h; exact inside _ hz
  refine ⟨⟨?_,fun h => necessary h.exists⟩,necessary⟩
  intro found; obtain ⟨z,hz,q⟩ := intermediate_value_Icc' zero_le_one fc
    (show v∈Icc (f 1) (f 0) by change v∈Icc (1/S 1) (1/S 0); rw [end1,end0]; exact ⟨found.1.le,
      found.2.le⟩)
  have iz : z∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hz.1 (fun e => found.2.ne (q.symm.trans (e ▸ end0))),
    lt_of_le_of_ne hz.2 (fun e => found.1.ne' ((e ▸ q).symm.trans end1))⟩
  refine ⟨X z,⟨(repr _ iz).1,(repr _ iz).2.1,(repr _ iz).2.2.trans q⟩,?_⟩
  intro x hx; obtain ⟨w,hw,rfl,e⟩ := loc _ hx; rw [anti.injOn ⟨hw.1.le,hw.2.le⟩ hz (e.trans q.symm)]

end MathlibExt.Probability
