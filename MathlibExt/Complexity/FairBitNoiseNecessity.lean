/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real Filter
open scoped Topology

private lemma curvature (s c : ℝ) (hs : 0 < s) :
    Tendsto (fun t : ℝ => (log (((1+c*t)^s+(1-c*t)^s)/2)/s)/t^2)
      (𝓝[>] 0) (𝓝 ((s-1)*c^2/2)) := by
  let M (t : ℝ) := ((1+c*t)^s+(1-c*t)^s)/2
  let D (t : ℝ) := (s*c/2)*((1+c*t)^(s-1)-(1-c*t)^(s-1))
  have a (t u : ℝ) (ne : 1+c*t≠0) : HasDerivAt (fun y : ℝ => (1+c*y)^u)
      (c*u*(1+c*t)^(u-1)) t := by
    simpa using (((hasDerivAt_id t).const_mul c).const_add 1).rpow_const (p := u) (Or.inl ne)
  have b (t u : ℝ) (ne : 1-c*t≠0) : HasDerivAt (fun y : ℝ => (1-c*y)^u)
      (-c*u*(1-c*t)^(u-1)) t := by
    simpa using (((hasDerivAt_id t).const_mul c).const_sub 1).rpow_const (p := u) (Or.inl ne)
  have dm t (l : 1+c*t≠0) (r : 1-c*t≠0) : HasDerivAt M (D t) t := by
    convert ((a t s l).add (b t s r)).div_const 2 using 1; dsimp only [D]; ring
  have m0 : M 0=1 := by norm_num [M]
  have d0 : D 0=0 := by simp [D]
  have dder : HasDerivAt D (s*(s-1)*c^2) 0 := by
    convert (((a 0 (s-1) (by simp)).sub (b 0 (s-1) (by simp))).const_mul (s*c/2)) using 1
    simp; ring
  have rate : Tendsto (fun t => D t/t) (𝓝[>] 0) (𝓝 (s*(s-1)*c^2)) := by
    simpa only [zero_add,d0,sub_zero,smul_eq_mul,div_eq_inv_mul] using dder.tendsto_slope_zero_right
  have mlim : Tendsto M (𝓝[>] 0) (𝓝 1) :=
    m0 ▸ (dm 0 (by simp) (by simp)).continuousAt.continuousWithinAt
  have ml := mlim.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have plus : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<1+c*t := by
    apply nhdsWithin_le_nhds
    exact (show ContinuousAt (fun t : ℝ => 1+c*t) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have minus : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<1-c*t := by
    apply nhdsWithin_le_nhds
    exact (show ContinuousAt (fun t : ℝ => 1-c*t) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  change Tendsto (fun t => (log (M t)/s)/t^2) _ _
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun t => (D t/M t)/s) (g' := fun t => 2*t)
  · filter_upwards [plus,minus,ml] with t l r m; exact ((dm t l.ne' r.ne').log m.ne').div_const s
  · exact .of_forall fun t => by simpa using (hasDerivAt_pow 2 t)
  · filter_upwards [self_mem_nhdsWithin] with t (h : 0<t); positivity
  · simpa using (mlim.log (by norm_num)).div_const s
  · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2
  · have H := ((rate.div mlim (by norm_num)).div_const s).div_const 2
    convert H using 2 with t
    · change D t / M t / s / (2*t)= D t/t / M t / s / 2; ring
    · field_simp

/-- **Necessary noise threshold for affine tests of a fair bit.**
For finite real exponents $1\le p<q$ and nonnegative multiplier $r$, assume the
$q$-norm of $a+rbX$ is at most the $p$-norm of $a+bX$ for every real offset and slope,
where $X$ is a fair sign. Then $(q-1)r^2\le p-1$, equivalently the multiplier cannot
exceed $\sqrt{(p-1)/(q-1)}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Remark 10.6, p. 287, with Fact 10.7(4), p. 288, and Exercise 9.10(b), p.
272. The remark and fact give the necessary threshold in the book's hypercontractive range; the
exercise asks for its derivation. The fair-sign implication for an unrestricted nonnegative
candidate multiplier is proved here. -/
theorem fair_bit_noise_necessity (p q r : ℝ) (hp : 1 ≤ p) (pq : p < q) (hr : 0 ≤ r)
    (all : ∀ a b : ℝ, ((|a+r*b|^q + |a-r*b|^q)/2)^(1/q) ≤
      ((|a+b|^p + |a-b|^p)/2)^(1/p)) :
    (q-1)*r^2 ≤ p-1 ∧ r ≤ sqrt ((p-1)/(q-1)) := by
  have pp := zero_lt_one.trans_le hp; have qp := pp.trans pq
  have near (c : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<1+c*t ∧ 0<1-c*t := by
    apply nhdsWithin_le_nhds
    exact ((show ContinuousAt (fun t : ℝ => 1+c*t) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))).and
      ((show ContinuousAt (fun t : ℝ => 1-c*t) 0 by fun_prop).eventually
        (lt_mem_nhds (by norm_num)))
  have bound := le_of_tendsto_of_tendsto (curvature q r qp) (curvature p 1 pp) (by
    filter_upwards [near r,near 1] with t h j; simp only [one_mul] at j ⊢
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have H := all 1 t; rw [abs_of_pos h.1,abs_of_pos h.2,abs_of_pos j.1,abs_of_pos j.2] at H
    have u : 0 < ((1+r*t)^q+(1-r*t)^q)/2 :=
      div_pos (add_pos (rpow_pos_of_pos h.1 _) (rpow_pos_of_pos h.2 _)) (by norm_num)
    have v : 0 < ((1+t)^p+(1-t)^p)/2 :=
      div_pos (add_pos (rpow_pos_of_pos j.1 _) (rpow_pos_of_pos j.2 _)) (by norm_num)
    have d := log_le_log (rpow_pos_of_pos u _) H
    rw [log_rpow u,log_rpow v] at d; simpa only [one_div,div_eq_inv_mul,mul_one] using d)
  have cut : (q-1)*r^2≤p-1 := by nlinarith only [bound]
  refine ⟨cut,(sq_le_sq₀ hr (sqrt_nonneg _)).mp ?_⟩
  rw [sq_sqrt (div_nonneg (sub_nonneg.mpr hp) (by linarith))]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith only [cut])

end MathlibExt.Complexity
