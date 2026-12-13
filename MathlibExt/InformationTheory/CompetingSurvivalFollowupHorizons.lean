/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Two survival readings decide whether a fourth exposure always separates better than a third.**
Two unobserved classes have different per-period survival probabilities in $[0,1]$, constant
across independent ticks. The common first reading is $0<m<1$ and the second is $k=m^2+v$,
where $0<v<m(1-m)$. Write the lower rate as $m-d$. The upper rate is $m+v/d$, and its class
weight is $d^2/(v+d^2)$, so all fits are indexed by $v/(1-m)\le d\le m$. With the same
absolute precision at each horizon, the fourth-period separation strictly exceeds the third
for every two different fits exactly when $2k\ge m$. Below that threshold, at these very
same readings, some fits are better distinguished at three and others at four. Here a
separation is the positive difference, taking the smaller $d$ first.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.2, p. 265, considers a finite collection of source laws.
Proved here: the comparison of follow-up exposure choices for hidden survival classes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem competing_survival_followup_horizons (m v : ℝ) (hm : m ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) (m * (1 - m))) :
    let I := Icc (v/(1-m)) m
    let F := fun (n : ℕ) (d : ℝ) => (v*(m-d)^n+d^2*(m+v/d)^n)/(v+d^2)
    let A := fun n d e => F n d-F n e
    ((∀ d∈I,∀ e∈I,d<e → A 3 d e<A 4 d e) ↔ m≤2*(m^2+v)) ∧
      (2*(m^2+v)<m → (∃ d∈I,∃ e∈I,d<e ∧ A 4 d e<A 3 d e) ∧
        (∃ d∈I,∃ e∈I,d<e ∧ A 3 d e<A 4 d e)) := by
  intro I F A; obtain ⟨mp,mu⟩ := hm; obtain ⟨vp,vu⟩ := hv
  let L := v/(1-m); let S := fun d : ℝ => 2*m+v/d-d; let k := m^2+v
  have guard : 0<1-m := sub_pos.mpr mu; have lp : 0<L := div_pos vp guard
  have lm : L<m := (div_lt_iff₀ guard).mpr vu
  have lI : L∈I := ⟨le_rfl,lm.le⟩; have mI : m∈I := ⟨lm.le,le_rfl⟩
  have dp d (h : d∈I) : 0<d := lp.trans_le h.1
  have d3 d (h : d∈I) : F 3 d=m*k+v*S d := by
    dsimp only [F,k,S]; field_simp [(dp d h).ne',(by positivity : 0<v+d^2).ne']; ring
  have d4 d (h : d∈I) : F 4 d=k^2+v*(S d)^2 := by
    dsimp only [F,k,S]; field_simp [(dp d h).ne',(by positivity : 0<v+d^2).ne']; ring
  have order : StrictAntiOn S I := by
    intro d hd e he de; dsimp only [S]; have q := div_le_div_of_nonneg_left vp.le (dp d hd) de.le
    linarith
  have comp d (hd : d∈I) e (he : e∈I) (de : d<e) :
      (A 3 d e<A 4 d e ↔ 1<S d+S e) ∧ (A 4 d e<A 3 d e ↔ S d+S e<1) := by
    have pos := mul_pos vp (sub_pos.mpr (order hd he de)); have eq :
        A 4 d e-A 3 d e=(v*(S d-S e))*(S d+S e-1) := by
      dsimp only [A]; rw [d3 _ hd,d3 _ he,d4 _ hd,d4 _ he]; ring
    constructor <;> constructor <;> intro h
    · have z : 0<(v*(S d-S e))*(S d+S e-1) := eq ▸ sub_pos.mpr h
      linarith only [pos_of_mul_pos_right z pos.le]
    · nlinarith only [eq,mul_pos pos (sub_pos.mpr h)]
    · have z : (v*(S d-S e))*(S d+S e-1)<0 := eq ▸ sub_neg.mpr h
      linarith only [neg_of_mul_neg_right z pos.le]
    · nlinarith only [eq,mul_neg_of_pos_of_neg pos (sub_neg.mpr h)]
  have sm : m*S m=k := by dsimp only [S,k]; field_simp [mp.ne']; ring
  have sl : S L=1+m-L := by dsimp only [S,L]; field_simp [mp.ne',guard.ne',vp.ne']; ring
  have hi : 1<S L := by rw [sl]; linarith
  have lo : 0<S m := by dsimp only [S]; linarith only [div_pos vp mp,mp]
  have opportunity : A 3 L m<A 4 L m := (comp _ lI _ mI lm).1.mpr (by linarith)
  have early (small : 2*k<m) : ∃ d∈I,d<m ∧ A 4 d m<A 3 d m := by
    have z : 2*S m<1 := by
      apply (lt_of_mul_lt_mul_left _ mp.le); nlinarith only [sm,small]
    let y := (S m+1/2)/2
    have yl : S m<y := by dsimp only [y]; linarith
    have yu : y<1/2 := by dsimp only [y]; linarith
    have cont : ContinuousOn S I := by
      apply ContinuousOn.sub _ continuousOn_id
      apply ContinuousOn.add continuousOn_const; exact continuousOn_const.div continuousOn_id
        (fun d hd => (dp d hd).ne')
    obtain ⟨d,hd,sd⟩ := intermediate_value_Icc' lm.le cont
      (show y∈Icc (S m) (S L) from ⟨yl.le,by linarith⟩)
    have dm : d<m := hd.2.lt_of_ne (fun a => by rw [a] at sd; linarith)
    exact ⟨d,hd,dm,(comp _ hd _ mI dm).2.mpr (by rw [sd]; linarith)⟩
  constructor
  · constructor
    · intro all; by_contra! small; obtain ⟨d,hd,dm,h⟩ := early small
      exact h.not_gt (all d hd m mI dm)
    · intro budget d hd e he de; apply (comp _ hd _ he de).1.mpr
      have z : 1≤2*S m := by apply (le_of_mul_le_mul_left _ mp); nlinarith only [budget,sm]
      have h1 := order.antitoneOn he mI he.2; have h2 := order hd he de; linarith
  · intro small; obtain ⟨d,hd,dm,h⟩ := early small
    exact ⟨⟨d,hd,m,mI,dm,h⟩,⟨L,lI,m,mI,lm,opportunity⟩⟩

end InformationTheory
