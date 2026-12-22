/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **The age saving from duration-aware waiting saturates at the longer service time.**
An update takes time $s$ with probability $p\in(0,1)$ and otherwise $l>s\ge0$. Service
choices on successive updates are independent. After delivery choose a nonnegative wait
according to the duration just seen, with the same mean interval $T$ as a constant wait;
assume $T$ is at least the mean duration. Measure age as the time since generation of the
last delivered update. Twice $T$ times the largest reduction in time-average age over a
constant wait equals $p(1-p)(l-s)^2-(1-p)(l-T)_+^2/p$, where $x_+=\max(0,x)$.
Thus the entire service-time variance is saved on this scale exactly for $T\ge l$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 418, displays the Wiener covariance $\min(s,t)$. Proved here: the
resulting unit squared prediction loss per unit of staleness and the sharp two-duration
age saving.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem status_wait_variance_plateau (s l p T : ℝ) (hs : 0 ≤ s) (sl : s < l)
    (pi : p ∈ Ioo (0 : ℝ) 1) (budget : p * s + (1 - p) * l ≤ T) :
    let m := p*s+(1-p)*l; let w := T-m; let V := p*(1-p)*(l-s)^2
    let area := fun d x : ℝ => p*(d*(x+s)+(x+s)^2/2)+(1-p)*(d*(x+l)+(x+l)^2/2)
    let age := fun x y : ℝ => (p*area s x+(1-p)*area l y)/T
    let saves := {z : ℝ | ∃ x≥0,∃ y≥0,p*x+(1-p)*y=w ∧ z=2*T*(age w w-age x y)}
    let Z := V-(1-p)*(max 0 (l-T))^2/p
    IsGreatest saves Z ∧ (Z=V ↔ l≤T) := by
  intro m w V area age saves Z
  have pp := pi.1; have qp := sub_pos.mpr pi.2; have lp := hs.trans_lt sl
  have mp : 0<m := add_pos_of_nonneg_of_pos (mul_nonneg pp.le hs) (mul_pos qp lp)
  have wp : 0≤w := sub_nonneg.mpr budget; have tp := mp.trans_le budget
  have gain x y (e : p*x+(1-p)*y=w) : 2*T*(age w w-age x y)=V-(1-p)*(l+y-T)^2/p := by
    dsimp only [age,V]; field_simp; dsimp only [area,w,m] at e ⊢
    have ew : T=p*s+(1-p)*l+p*x+(1-p)*y := by linarith only [e]
    rw [ew]; ring
  let y := max 0 (T-l); let x := (w-(1-p)*y)/p
  have eq : p*x+(1-p)*y=w := by dsimp only [x]; field_simp; ring
  have xn : 0≤x := by
    dsimp only [x,y]; apply div_nonneg _ pp.le
    rcases le_total T l with a|a
    · rw [max_eq_left (sub_nonpos.mpr a)]; simpa using wp
    · rw [max_eq_right (sub_nonneg.mpr a)]; dsimp only [w,m]
      nlinarith only [mul_nonneg pp.le ((sl.le.trans a) |> sub_nonneg.mpr)]
  have id : l+y-T=max 0 (l-T) := by
    dsimp only [y]; rcases le_total T l with a|a
    · rw [max_eq_left (sub_nonpos.mpr a),max_eq_right (sub_nonneg.mpr a)]; ring
    · rw [max_eq_right (sub_nonneg.mpr a),max_eq_left (sub_nonpos.mpr a)]; ring
  refine ⟨⟨⟨x,xn,y,le_max_left _ _,eq,by rw [gain _ _ eq,id]⟩,?_⟩,?_⟩
  · rintro _ ⟨u,_,v,vn,e,rfl⟩; rw [gain _ _ e]; dsimp only [Z]
    apply sub_le_sub_left _ V; apply div_le_div_of_nonneg_right _ pp.le
    apply mul_le_mul_of_nonneg_left _ qp.le; rcases le_total T l with h|h
    · rw [max_eq_right (sub_nonneg.mpr h)]; nlinarith only [sq_nonneg v,
        mul_nonneg vn (sub_nonneg.mpr h)]
    · rw [max_eq_left (sub_nonpos.mpr h),zero_pow (by decide : 2≠0)]; exact sq_nonneg _
  · dsimp only [Z]; constructor
    · intro e; by_contra! h; rw [max_eq_right (sub_pos.mpr h).le] at e
      linarith only [e,div_pos (mul_pos qp (sq_pos_of_pos (sub_pos.mpr h))) pp]
    · intro e; rw [max_eq_left (sub_nonpos.mpr e)]; ring

end InformationTheory
