/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **A neutral power transfer calibrates a fallible channel pilot and predicts its next sign.**
Two parallel Gaussian links differ in noise floor by $2d>0$. Start with the same transmit
power on both and shift $x\in(0,d)$ toward the one reported stronger by a pilot. It points
to the correct link with probability $p$. Write $m>2d$ for the average of noise plus signal
power before the transfer; only loads where the transfer is feasible are considered. Apart
from an additive constant and a positive scale, use the expected log throughput. Its marginal
in $x$ vanishes exactly when $2p-1=x(m^2+d^2-x^2)/[d(m^2-d^2+x^2)]$. In that case $x$ is
strictly below $(2p-1)d$, and the marginal at the same transfer is positive at another load
$M>2d$ precisely when $M>m$. Equalizing posterior mean noise floors would over-transfer.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.9, p. 176, poses a Gaussian water-filling problem.
Proved here: the reliability inferred from a neutral transfer and its load-dependent reversal.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fallible_pilot_power_contrast (d m x p : ℝ) (dp : 0 < d) (ml : 2 * d < m)
    (xp : 0 < x) (xd : x < d) :
    let F := fun (s t : ℝ) => p*(log (s+t-d)+log (s-t+d))+
      (1-p)*(log (s+t+d)+log (s-t-d))
    let U := fun s : ℝ => s^2-d^2+x^2
    let E := x*(m^2+d^2-x^2)/(d*U m)
    (deriv (F m) x=0 ↔ 2*p-1=E) ∧ (deriv (F m) x=0 → x<(2*p-1)*d ∧
      ∀ M>2*d,0<deriv (F M) x ↔ m<M) := by
  intro F U E
  let N := fun s : ℝ => (2*p-1)*d*U s-x*(s^2+d^2-x^2)
  let D := fun s : ℝ => (s+x-d)*(s-x+d)*(s+x+d)*(s-x-d)
  have signs s (sl : 2*d<s) : 0<s+x-d ∧ 0<s-x+d ∧ 0<s+x+d ∧ 0<s-x-d := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [sl,xp,xd,dp]
  have denom s (sl : 2*d<s) : 0<D s := by obtain ⟨a,b,c,e⟩ := signs _ sl; dsimp only [D]; positivity
  have num s (sl : 2*d<s) : deriv (F s) x=2*N s/D s := by
    obtain ⟨a,b,c,e⟩ := signs _ sl
    have f := (((((hasDerivAt_id x).const_add s).sub_const d).log a.ne').add
      ((((hasDerivAt_id x).const_sub s).add_const d).log b.ne'))
    have g := (((((hasDerivAt_id x).const_add s).add_const d).log c.ne').add
      ((((hasDerivAt_id x).const_sub s).sub_const d).log e.ne'))
    have h : HasDerivAt (F s) (2*N s/D s) x := by
      convert ((f.const_mul p).add (g.const_mul (1-p))) using 1 <;> first | rfl |
        dsimp only [N,U,D,id_eq]; field_simp; ring
    exact h.deriv
  have u : 0<U m := by
    dsimp only [U]; nlinarith only [mul_pos (by linarith only [ml,dp] : 0<m-d)
      (by linarith only [ml,dp] : 0<m+d),sq_nonneg x]
  have fit : deriv (F m) x=0 ↔ 2*p-1=E := by
    rw [num _ ml,div_eq_zero_iff,mul_eq_zero,or_iff_left (denom _ ml).ne',
      or_iff_right (by norm_num : (2:ℝ)≠0)]
    dsimp only [N,E]; rw [eq_div_iff (mul_pos dp u).ne']
    constructor <;> intro z <;> linarith only [z]
  refine ⟨fit,?_⟩; intro e; have eq := (eq_div_iff (mul_pos dp u).ne').mp (fit.mp e)
  have margin : x<(2*p-1)*d := by
    apply (mul_lt_mul_iff_left₀ u).mp; rw [mul_assoc,eq]; dsimp only [U]
    nlinarith only [mul_pos xp (mul_pos (sub_pos.mpr xd) (add_pos dp xp))]
  refine ⟨margin,?_⟩; intro M hm
  have gap : N M=((2*p-1)*d-x)*(M-m)*(M+m) := by dsimp only [N,U] at eq ⊢; linarith only [eq]
  rw [num _ hm,div_pos_iff_of_pos_right (denom _ hm),
    mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2),
    gap,mul_pos_iff_of_pos_right (by linarith only [ml,hm,dp] : 0<M+m),
    mul_pos_iff_of_pos_left (sub_pos.mpr margin),sub_pos]

end InformationTheory
