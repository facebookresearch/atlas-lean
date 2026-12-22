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

/-- **Exact strength and intercept ambiguity of association after logistic selection.**
Two independent bits have interior success probabilities. Their selection odds at
pattern $(i,j)$ are $x u^{2i}v^{2j}$, where $u,v>1$ and $x>0$. In either the selected
or the unselected population, the two-bit cross-product ratio has the same value
$R(x)<1$. Its least value is $(u+v)^2/(1+uv)^2$, attained only at $x=1/(uv)$.
Two intercept odds give the same observed association exactly when they agree or
their product is $1/(uv)^2$. Normalization within a selection stratum cancels.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, sets up independent binary coordinates with
individual biases. The selection-induced odds-ratio minimum and the two possible intercepts is
proved here. -/
theorem logistic_selection_association (p q u v : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) (hu : 1 < u) (hv : 1 < v) :
    let odds := fun x (i j : Bool) => x*(if i then u^2 else 1)*(if j then v^2 else 1)
    let base := fun (i j : Bool) => (if i then p else 1-p)*(if j then q else 1-q)
    let W := fun x (b i j : Bool) => base i j*(if b then odds x i j else 1)/(1+odds x i j)
    let R := fun x => (1+x*u^2)*(1+x*v^2)/((1+x)*(1+x*(u*v)^2))
    let lo := (u+v)^2/(1+u*v)^2
    (∀ x>0, (∀ b,W x b true true*W x b false false/(W x b true false*W x b false true)=R x) ∧
      R x<1 ∧ lo≤R x ∧ (lo=R x ↔ x=1/(u*v))) ∧
      ∀ x>0,∀ y>0,R x=R y ↔ x=y ∨ x*y*(u*v)^2=1 := by
  intro odds base W R lo
  have pu := zero_lt_one.trans hu; have pv := zero_lt_one.trans hv
  have du : 0<u^2-1 := by nlinarith only [mul_pos (sub_pos.mpr hu) (show 0<u+1 by linarith)]
  have dv : 0<v^2-1 := by nlinarith only [mul_pos (sub_pos.mpr hv) (show 0<v+1 by linarith)]
  let d := fun x : ℝ => (1+x)*(1+x*(u*v)^2)
  have pos x (px : 0<x) : 0<d x := by dsimp only [d]; positivity
  have gap x (px : 0<x) : 1-R x=x*(u^2-1)*(v^2-1)/d x := by
    dsimp only [R,d]; field_simp; ring
  have floor x (px : 0<x) : R x-lo=(u^2-1)*(v^2-1)*(x*u*v-1)^2/(d x*(1+u*v)^2) := by
    dsimp only [R,lo,d]; field_simp; ring
  constructor
  · intro x px; have g := gap x px; have f := floor x px
    have d2 : 0<d x*(1+u*v)^2 := mul_pos (pos _ px) (by positivity)
    have nz := (mul_pos du dv).ne'
    refine ⟨?_,by linarith only [g,div_pos (mul_pos (mul_pos px du) dv) (pos x px)],
      sub_nonneg.mp (f ▸ div_nonneg (mul_nonneg (mul_pos du dv).le (sq_nonneg _)) d2.le),?_⟩
    · intro b; cases b <;> dsimp [W,base,odds,R] <;>
        field_simp [hp.1.ne',hq.1.ne',(sub_pos.mpr hp.2).ne',(sub_pos.mpr hq.2).ne']
    · rw [eq_comm,←sub_eq_zero,f,div_eq_zero_iff,or_iff_left d2.ne',mul_eq_zero,or_iff_right nz,
        pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero,eq_div_iff (mul_pos pu pv).ne',mul_assoc]
  · intro x px y py
    have e : R x-R y=(u^2-1)*(v^2-1)*(y-x)*(1-x*y*(u*v)^2)/(d x*d y) := by
      have h := gap x px; have g := gap y py
      rw [show R x-R y=(1-R y)-(1-R x) by ring,g,h]; dsimp only [d]; field_simp; ring
    rw [←sub_eq_zero,e,div_eq_zero_iff,or_iff_left (mul_pos (pos x px) (pos y py)).ne']
    simp only [mul_eq_zero,du.ne',dv.ne',false_or,sub_eq_zero]; exact or_congr eq_comm eq_comm

end MathlibExt.Probability
