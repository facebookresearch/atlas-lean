/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Pool two readings for least regret when only an interval for their covariance is known.**
Let the two unbiased readings have variances $a<b$ and covariance in $[l,h]$, where
$l<h$ and the variance of the difference stays positive. For each covariance
compare the variance of a signed linear pool to the variance of the best unbiased linear
pool at that covariance. Put $L=a+b-2h$, $H=a+b-2l$. The unique minimax weight on the
second reading is $(1-(b-a)/\sqrt{LH})/2$. Its endpoint regrets agree, and their common
value is $(b-a)^2(1/\sqrt L-1/\sqrt H)^2/4$. No interior covariance raises this value.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.16, p. 667, poses a minimax covariance estimation question.
Proved here: the unknown-covariance pooling rule for regret against a covariance-aware oracle.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem covariance_oracle_regret_fusion (a b l h : ℝ) (ab : a < b) (lh : l < h)
    (hp : 2 * h < a + b) :
    let s := fun c : ℝ => a+b-2*c; let d := b-a
    let V := fun w c : ℝ => a*(1-w)^2+b*w^2+2*c*w*(1-w)
    let O := fun c : ℝ => (1-d/s c)/2
    let E := fun w c : ℝ => V w c-V (O c) c
    let p := sqrt (s h); let q := sqrt (s l); let t := (1-d/(p*q))/2
    let R := (d*(1/p-1/q))^2/4
    (∀ c∈Icc l h,E t c≤R) ∧ E t l=R ∧ E t h=R ∧
      ∀ w B : ℝ,(∀ c∈Icc l h,E w c≤B) → R≤B ∧ (B=R → w=t) := by
  intro s d V O E p q t R
  have small : 0<s h := by dsimp only [s]; linarith only [hp]
  have less : s h<s l := by dsimp only [s]; linarith only [lh]
  have pp : 0<p := sqrt_pos.mpr small; have qp : 0<q := sqrt_pos.mpr (small.trans less)
  have ps : p^2=s h := sq_sqrt small.le; have qs : q^2=s l := sq_sqrt (small.trans less).le
  have pq : p<q := sqrt_lt_sqrt small.le less; have dp := sub_pos.mpr ab
  have sPos := small.trans less
  have form w c (cp : 0<s c) : E w c=s c*(w-O c)^2 := by
    dsimp only [E,V,O]; field_simp [cp.ne']; dsimp only [s,d]; ring
  have diff c (cp : 0<s c) : R-E t c=
      d^2*(s c-p^2)*(q^2-s c)/(4*p^2*q^2*s c) := by
    rw [form _ _ cp]; dsimp only [R,t,O]; field_simp; ring
  have lo : E t l=R := by
    have e := diff l (small.trans less); rw [qs,sub_self] at e
    simpa using (sub_eq_zero.mp (by simpa using e : R-E t l=0)).symm
  have hi : E t h=R := by
    have e := diff h small; rw [ps,sub_self] at e; simp only [mul_zero,zero_mul,zero_div] at e
    linarith only [e]
  have one : O h<t := by
    dsimp only [O,t]; rw [←ps]; field_simp; nlinarith only [mul_pos dp (sub_pos.mpr pq)]
  have two : t<O l := by
    dsimp only [O,t]; rw [←qs]; field_simp; nlinarith only [mul_pos dp (sub_pos.mpr pq)]
  refine ⟨?_,lo,hi,?_⟩
  · intro c hc; have ch : s h≤s c := by dsimp only [s]; linarith only [hc.2]
    have cl : s c≤s l := by dsimp only [s]; linarith only [hc.1]
    apply sub_nonneg.mp; rw [diff _ (small.trans_le ch),ps,qs]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ch)) (sub_nonneg.mpr
      cl)) (by have z := small.trans_le ch; positivity)
  · intro w B all; by_cases e : w=t
    · subst w; exact ⟨lo ▸ all l ⟨le_rfl,lh.le⟩,fun _ => rfl⟩
    have strict : R<B := by
      rcases lt_or_gt_of_ne e with left|right
      · apply lt_of_lt_of_le _ (all l ⟨le_rfl,lh.le⟩)
        rw [←lo,form _ _ (small.trans less),form _ _ (small.trans less)]
        apply mul_lt_mul_of_pos_left _ (small.trans less)
        nlinarith only [mul_pos (sub_pos.mpr left) (show 0<2*O l-w-t by linarith only [two,left])]
      · apply lt_of_lt_of_le _ (all h ⟨lh.le,le_rfl⟩); rw [←hi,form _ _ small,form _ _ small]
        apply mul_lt_mul_of_pos_left _ small
        nlinarith only [mul_pos (sub_pos.mpr right) (show 0<w+t-2*O h by linarith only [one,right])]
    exact ⟨strict.le,fun eq => False.elim (strict.ne' eq)⟩

end InformationTheory
