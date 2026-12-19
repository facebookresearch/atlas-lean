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

/-- **A four-score threshold report changes from an equalizer to an interior-only minimax rule.**
Assume $0<a<1/2$ and $0<p<1/2$. The scores are $0,a,1-a,1$; the adjacent cuts have probabilities
$p,1-2p,p$. At each cut its observed bit must be decoded without bias at all four scores. The
optimal deterministic payments are unique. When $p(1-a)\le a$, all four variances tie; above
that threshold the two interior risks alone are worst. Allowing any asymmetry between mirrored
reports cannot improve the guarantee.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.14, p. 37, motivates variance for a finite score. The minimax
one-threshold rule and its support change are proved here. -/
theorem four_score_threshold_risk_switch (a p : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    let q := 1-2*p; let A := a/p; let B := (1-2*a)/q
    let u := (1-A)/2; let v := (1-B)/2
    let off := fun k z => (![u+k+z,v-2*p*z/q,u-k+z] : Fin 3 → ℝ)
    let cost := fun k z (j : Fin 4) =>
      let g := off k z; let t := (![0,a,1-a,1] : Fin 4 → ℝ) j
      p*(g 0+(if 0<j.val then A else 0)-t)^2+q*(g 1+(if 1<j.val then B else 0)-t)^2+
        p*(g 2+(if 2<j.val then A else 0)-t)^2
    let W := fun k z => max (max (cost k z 0) (cost k z 3)) (max (cost k z 1) (cost k z 2))
    let K := max (-(1-a)/2) (-(a/(2*p)))
    (∀ k z,W K 0≤W k z ∧ (W K 0=W k z ↔ k=K ∧ z=0)) ∧
      (cost K 0 0=cost K 0 3 ∧ cost K 0 1=cost K 0 2 ∧
        (cost K 0 0=cost K 0 1 ↔ p*(1-a)≤a) ∧ (cost K 0 0<cost K 0 1 ↔ a<p*(1-a))) := by
  intro q A B u v off cost W K; have pp := hp.1; have ap := ha.1
  have pq : 0<q := by dsimp only [q]; linarith only [hp.2]
  let C := 2*p*u^2+q*v^2; let E := fun k => C+2*p*k^2
  let I := fun k => E k+a*(1-a)+2*a*k
  have c0 k : cost k 0 0=E k ∧ cost k 0 3=E k ∧ cost k 0 1=I k ∧ cost k 0 2=I k := by
    refine ⟨?_,?_,?_,?_⟩ <;> norm_num [cost,off,E,I,C,u,v,A,B] <;>
      field_simp [pp.ne',pq.ne'] <;> dsimp only [q] <;> ring
  have sym k z : (cost k z 0+cost k z 3)/2=E k+2*p*z^2/q ∧
      (cost k z 1+cost k z 2)/2=I k+2*p*z^2/q := by
    constructor <;> norm_num [cost,off,E,I,C,u,v,A,B] <;>
      field_simp [pp.ne',pq.ne'] <;> dsimp only [q] <;> ring
  have lower k z : max (E k) (I k)+2*p*z^2/q≤W k z := by
    dsimp only [W]; rw [←max_add_add_right]; apply max_le
    · rw [←(sym k z).1]; exact (show (cost k z 0+cost k z 3)/2≤max (cost k z 0) (cost k z 3) by
        linarith only [le_max_left (cost k z 0) (cost k z 3),le_max_right (cost k z 0)
          (cost k z 3)]).trans (le_max_left ..)
    · rw [←(sym k z).2]; exact (show (cost k z 1+cost k z 2)/2≤max (cost k z 1) (cost k z 2) by
        linarith only [le_max_left (cost k z 1) (cost k z 2),le_max_right (cost k z 1)
          (cost k z 2)]).trans (le_max_right ..)
  let c := -(1-a)/2; let b := -(a/(2*p))
  have sign : b≤c ↔ p*(1-a)≤a := by
    dsimp only [b,c]; rw [neg_div,neg_le_neg_iff,div_le_div_iff₀ (by norm_num) (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  have tie : I c=E c := by dsimp only [I,c]; ring
  have eqW k : W k 0=max (E k) (I k) := by rcases c0 k with ⟨e,f,g,h⟩; simp [W,e,f,g,h]
  have quad k : I k-I b=2*p*(k-b)^2 := by dsimp only [I,E,b]; field_simp; ring
  have choose : ∀ k,k≠K → max (E K) (I K)<max (E k) (I k) := by
    intro k ne; by_cases small : b≤c
    · have use : K=c := max_eq_left small; rw [use,tie,max_self]
      rcases lt_or_gt_of_ne (ne_of_ne_of_eq ne use) with left|right
      · apply lt_of_lt_of_le _ (le_max_left ..); have neg : c<0 := by
          dsimp only [c]; linarith only [ha.2]
        dsimp only [E]
        nlinarith only [mul_pos (mul_pos pp (sub_pos.mpr left)) (show 0< -k-c by linarith only
          [left,neg])]
      · apply lt_of_lt_of_le _ (le_max_right ..); rw [←tie]
        have more : 0<k+c-2*b := by linarith only [small,right]
        nlinarith only [quad k,quad c,mul_pos (mul_pos pp (sub_pos.mpr right)) more]
    · have less := lt_of_not_ge small; have use : K=b := max_eq_right less.le
      have high : E b<I b := by
        dsimp only [I]; dsimp only [c] at less; nlinarith only [mul_pos ap (sub_pos.mpr less)]
      rw [use,max_eq_right high.le]; apply lt_of_lt_of_le _ (le_max_right ..)
      nlinarith only [quad k,mul_pos pp (sq_pos_of_ne_zero (sub_ne_zero.mpr
        (ne_of_ne_of_eq ne use)))]
  have gt k z (ne : k≠K ∨ z≠0) : W K 0<W k z := by
    rw [eqW]; apply lt_of_lt_of_le _ (lower k z); rcases ne with h|h
    · have e := choose k h
      linarith only [e,div_nonneg (mul_nonneg (show 0≤2*p by positivity) (sq_nonneg z)) pq.le]
    · by_cases q : k=K
      · subst k
        linarith only [div_pos (mul_pos (show 0<2*p by positivity) (sq_pos_of_ne_zero h)) pq]
      · have e := choose k q
        linarith only [e,div_pos (mul_pos (show 0<2*p by positivity) (sq_pos_of_ne_zero h)) pq]
  refine ⟨?_,?_⟩
  · intro k z; by_cases eq : k=K ∧ z=0
    · obtain ⟨rfl,rfl⟩ := eq; simp
    · have e := gt k z (by tauto); exact ⟨e.le,by simp [e.ne,eq]⟩
  · rcases c0 K with ⟨e,f,g,h⟩; rw [e,f,g,h]; refine ⟨rfl,rfl,?_⟩
    by_cases low : b≤c
    · have use : K=c := max_eq_left low
      rw [use,tie]; simp [sign.mp low,not_lt.mpr (sign.mp low)]
    · have lt := lt_of_not_ge low; have use : K=b := max_eq_right lt.le
      have high : E b<I b := by
        dsimp only [I]; dsimp only [c] at lt; nlinarith only [mul_pos ap (sub_pos.mpr lt)]
      simp [use,high,high.ne,mt sign.mpr low,lt_of_not_ge (mt sign.mpr low)]

end MathlibExt.Probability
