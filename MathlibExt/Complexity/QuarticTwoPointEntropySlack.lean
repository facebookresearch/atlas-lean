/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import MathlibExt.Probability.Hypercontractivity.TwoPointLSI
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Set

-- The statement with the entropy expanded; `quartic_two_point_entropy_slack` restates it with
-- `StatMech.Probability.tpl_ent`.
private theorem slack_expanded (b : ℝ) (hb : |b| ≤ 1) :
    let L := fun t : ℝ => t * log t
    let ent := (L ((1+b)^2)+L ((1-b)^2))/2-L (1+b^2)
    b^4/4 ≤ b^2-ent/2 ∧ (b^2=ent/2 ↔ b=0) := by
  intro L ent
  let F (x : ℝ) := x^2-((1+x)*L (1+x)+(1-x)*L (1-x)-L (1+x^2))/2-x^4/4
  let D (x : ℝ) := 2*x-L (1+x)+L (1-x)+x*log (1+x^2)-x^3
  have smoothL : Continuous L := continuous_mul_log
  have fcont : Continuous F := by dsimp only [F]; fun_prop
  have lcont : Continuous (fun x : ℝ => log (1+x^2)) :=
    (continuous_const.add (continuous_pow 2)).log (fun x => by
      change 1+x^2≠0; positivity)
  have dcont : Continuous D := by dsimp only [D]; fun_prop
  have derivs x (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt F (D x) x ∧
      HasDerivAt D (log (1+x^2)-log (1+x)-log (1-x)+2*x^2/(1+x^2)-3*x^2) x := by
    have plus : 1+x≠0 := by linarith [hx.1]
    have minus : 1-x≠0 := (sub_pos.mpr hx.2).ne'
    have sq : 1+x^2≠0 := by positivity
    have i := hasDerivAt_id x
    have p := i.const_add 1; have m := i.const_sub 1; have v := (i.pow 2).const_add 1
    have P := (hasDerivAt_mul_log plus).comp x p
    have M := (hasDerivAt_mul_log minus).comp x m
    have V := (hasDerivAt_mul_log sq).comp x v
    have en := (((p.mul P).add (m.mul M)).sub V).div_const 2
    have ff := ((i.pow 2).sub en).sub ((i.pow 4).div_const 4)
    have dd := ((((i.const_mul 2).sub P).add M).add (i.mul (v.log sq))).sub (i.pow 3)
    constructor
    · convert ff using 1
      · funext y; rfl
      · dsimp [D,L]; ring
    · convert dd using 1
      · funext y; rfl
      · dsimp; field_simp; ring
  have dn x (hx : x∈Ioo (0:ℝ) 1) : 0≤log (1+x^2)-log (1+x)-log (1-x)+2*x^2/(1+x^2)-3*x^2 := by
    have small : x^2<1 := by
      nlinarith only [mul_pos (sub_pos.mpr hx.2) (show 0<1+x by linarith [hx.1])]
    have logb := sum_range_le_log_div (sq_nonneg x) small 1
    rw [log_div (by positivity) (sub_pos.mpr small).ne',show 1-x^2=(1+x)*(1-x) by ring,
      log_mul (by linarith [hx.1]) (sub_pos.mpr hx.2).ne'] at logb
    norm_num at logb
    have z : x^2 ≤ 2*x^2/(1+x^2) := (le_div_iff₀ (by positivity)).mpr
      (by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr small.le)])
    linarith only [logb,z]
  have inside {x : ℝ} (hx : x∈interior (Icc (0:ℝ) 1)) : x∈Ioo (0:ℝ) 1 := by simpa using hx
  have dmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1) dcont.continuousOn
    (fun x hx => ((derivs x (inside hx)).2).hasDerivWithinAt) (fun x hx => dn x (inside hx))
  have D0 : D 0=0 := by simp [D,L]
  have fmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1) fcont.continuousOn
    (fun x hx => ((derivs x (inside hx)).1).hasDerivWithinAt) (fun x hx =>
      D0 ▸ dmon ⟨le_rfl,zero_le_one⟩ (interior_subset hx) (interior_subset hx).1)
  have fb := fmon ⟨le_rfl,zero_le_one⟩ ⟨abs_nonneg b,hb⟩ (abs_nonneg b)
  have even : F |b|=F b := by
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; dsimp only [F]; simp only [sub_neg_eq_add,← sub_eq_add_neg,neg_sq]
      rw [show (-b)^4=b^4 by ring]; ring
  rw [even] at fb; have low : b^4/4≤b^2-ent/2 := by
    dsimp [F,L] at fb; dsimp [ent,L]; simp only [log_pow]; norm_num at fb; linarith only [fb]
  refine ⟨low,⟨fun e => ?_,?_⟩⟩
  · exact (pow_eq_zero_iff (by decide : 4≠0)).mp (le_antisymm (by linarith) (by positivity))
  · rintro rfl; simp [ent,L]

/-- **The one-bit logarithmic Sobolev inequality has a uniform quartic remainder.**
For a fair sign $X$, set $Z=(1+bX)^2$ and let $\operatorname{Ent}(Z)=E[Z\log Z]-E[Z]\log E[Z]$,
that is `StatMech.Probability.tpl_ent` with weight $1/2$ and values $(1+b)^2$ and $(1-b)^2$.
For every $|b|\le1$, the gap $b^2-\operatorname{Ent}(Z)/2$ is at least $b^4/4$, and it is zero
exactly when $b=0$. The natural logarithm is used, with $0\log0=0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.26(a–b), pp. 320–321, which asks to establish the one-bit
log-Sobolev bound through the second derivative of its gap. A global quartic lower bound for the
gap, including the endpoints, is proved here. No product-space induction is claimed. -/
theorem quartic_two_point_entropy_slack (b : ℝ) (hb : |b| ≤ 1) :
    let ent := StatMech.Probability.tpl_ent (1 / 2) ((1 + b) ^ 2) ((1 - b) ^ 2)
    b ^ 4 / 4 ≤ b ^ 2 - ent / 2 ∧ (b ^ 2 = ent / 2 ↔ b = 0) := by
  intro ent
  have e : ent = ((1+b)^2*log ((1+b)^2)+(1-b)^2*log ((1-b)^2))/2-(1+b^2)*log (1+b^2) := by
    dsimp only [ent]; unfold StatMech.Probability.tpl_ent
    rw [show (1-1/2:ℝ)*(1+b)^2+1/2*(1-b)^2=1+b^2 by ring]; ring
  rw [e]; exact slack_expanded b hb

end MathlibExt.Complexity
