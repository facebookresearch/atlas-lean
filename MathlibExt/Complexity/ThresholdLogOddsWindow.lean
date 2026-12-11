/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Set

/-- **A wide threshold window contains a bias of bounded weighted slope.**
Let an increasing response $F$ rise from $e$ to $1-e$ on $[a,b]\subset(0,1)$, with
critical bias $m$ in this window. At some interior $x$, $x(1-x)F'(x)$ is exactly the
acceptance increment divided by the log-odds increment. If $b-a\ge c\,m(1-m)$, the
same weighted slope is at most $(1-2e)(1+1/c)$. For a Boolean threshold curve the
Margulis–Russo formula converts the weighted derivative to total influence up to the
factor specified by the output convention.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.28, p. 238, which asks to find bounded total influence inside
coarse monotone threshold windows via the Margulis–Russo formula. The finite log-odds secant
formula and explicit bound from the normalized window width are proved here for differentiable
increasing response curves; the Margulis–Russo derivative identification is not reproved. -/
theorem threshold_log_odds_window (F : ℝ → ℝ) {a b m e c : ℝ} (ha : 0 < a) (hb : b < 1)
    (ab : a < b) (hm : m ∈ Icc a b) (pc : F m = 1 / 2) (lo : F a = e) (hi : F b = 1 - e)
    (inc : StrictMonoOn F (Icc a b)) (cont : ContinuousOn F (Icc a b))
    (diff : DifferentiableOn ℝ F (Ioo a b)) (hc : 0 < c) (width : c * m * (1 - m) ≤ b - a) :
    let l := fun p : ℝ => log p-log (1-p)
    ∃ x ∈ Ioo a b, e < F x ∧ F x < 1-e ∧
      x*(1-x)*deriv F x = (1-2*e)/(l b-l a) ∧ x*(1-x)*deriv F x ≤ (1-2*e)*(1+1/c) ∧
      (F x < 1/2 ↔ x < m) := by
  intro l; have dl {p : ℝ} (h : p∈Icc a b) : HasDerivAt l (1/(p*(1-p))) p := by
    have pp := ha.trans_le h.1; have pq := h.2.trans_lt hb
    have nz : 1-id p≠0 := by dsimp; linarith
    have d := (hasDerivAt_log pp.ne').sub (((hasDerivAt_id p).const_sub 1).log nz)
    convert d using 1; · rfl
    dsimp; field_simp; ring
  have lc : ContinuousOn l (Icc a b) := fun x hx => (dl hx).continuousAt.continuousWithinAt
  have dli x (hx : x∈Ioo a b) := dl (Ioo_subset_Icc_self hx)
  obtain ⟨x,hx,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (deriv F) ab cont
    (fun x hx => ((diff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt) l
    (fun p => 1/(p*(1-p))) lc dli
  obtain ⟨y,hy,sl⟩ := exists_hasDerivAt_eq_slope l _ ab lc dli
  have yp := ha.trans hy.1; have yb := hy.2.trans hb
  have xp := ha.trans hx.1; have xb := hx.2.trans hb
  have wpos := sub_pos.mpr ab; have Y := mul_pos yp (sub_pos.mpr yb)
  have delta : 0<l b-l a := by
    apply (div_pos_iff_of_pos_right wpos).mp; rw [← sl]; exact one_div_pos.mpr Y
  have rate : x*(1-x)*deriv F x=(1-2*e)/(l b-l a) := by
    rw [hi,lo] at eq; field_simp [xp.ne',(sub_pos.mpr xb).ne'] at eq
    apply (eq_div_iff delta.ne').mpr; linarith only [eq]
  have step : y*(1-y) ≤ m*(1-m)+(b-a) := by
    have h : |(y-m)*(1-y-m)| ≤ b-a := by
      rw [abs_mul]
      have h1 : |y-m|≤b-a := abs_le.mpr ⟨by linarith [hy.1,hm.2],by linarith [hy.2,hm.1]⟩
      have h2 : |1-y-m|≤1 := abs_le.mpr ⟨by linarith [hm.2],by linarith [hm.1]⟩
      exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
    linarith only [(abs_le.mp h).2]
  have denom : 1/(l b-l a)=y*(1-y)/(b-a) := by
    field_simp [Y.ne',wpos.ne'] at sl; field_simp; linarith only [sl]
  have inc' := inc (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) ab; rw [lo,hi] at inc'
  refine ⟨x,hx,lo ▸ inc (left_mem_Icc.mpr ab.le) (Ioo_subset_Icc_self hx) hx.1,
    hi ▸ inc (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr ab.le) hx.2,rate,?_,?_⟩
  · rw [rate,div_eq_mul_one_div (1-2*e),denom]
    apply mul_le_mul_of_nonneg_left _ (by linarith); apply (div_le_iff₀ wpos).mpr
    field_simp; nlinarith only [mul_le_mul_of_nonneg_left step hc.le,width]
  · rw [← pc]; exact inc.lt_iff_lt (Ioo_subset_Icc_self hx) hm

end MathlibExt.Complexity
