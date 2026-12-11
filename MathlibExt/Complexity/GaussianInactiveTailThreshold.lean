/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Distributions.GaussianTail
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

/-- **A lower second threshold becomes inactive in a correlated Gaussian upper tail.**
For $0<r<1$, use independent standard normals $X,Z$ to form $Y=rX+\sqrt{1-r^2}Z$.
If $c<r$, the mass of $X>t,Y>ct$ divided by the mass of $X>t$ tends to one as $t$ tends
to infinity. For every $t\ge0$, the shortfall of that ratio below one is at most
$\tfrac12\exp(-(r-c)^2t^2/(2(1-r^2)))$. The assertion does not include $c=r$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.5(a), p. 314, which asks for a heuristic about unequal
concentric Boolean balls, including the regime b<ρa. The Gaussian assertion at a fixed ratio b/a
below ρ and a finite conditional error bound are proved here using the actual standard normal
law. No Boolean moderate-deviation transfer is claimed. -/
theorem gaussian_inactive_tail_threshold {r c : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hc : c < r) :
    let μ := gaussianReal 0 1
    let s := sqrt (1-r^2)
    let T := fun t : ℝ => (μ.prod μ).real {z : ℝ × ℝ | t<z.1 ∧ c*t<r*z.1+s*z.2}/μ.real (Ioi t)
    (∀ t ≥ (0:ℝ), 0≤1-T t ∧ 1-T t≤exp (-(((r-c)*t/s)^2)/2)/2) ∧ Tendsto T atTop (𝓝 1) := by
  intro μ s T
  have v : 0<1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr.2) (show 0<1+r by linarith [hr.1])]
  have sp : 0<s := sqrt_pos.mpr v
  have inc := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1:NNReal)≠0)
  have upper (t : ℝ) : μ.real (Ioi t)=1-cdf μ t := by
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,cdf_eq_real]
  have bound (t : ℝ) (ht : 0≤t) : 0≤1-T t ∧ 1-T t≤exp (-(((r-c)*t/s)^2)/2)/2 := by
    let u := (r-c)*t/s; have up : 0≤u := div_nonneg (mul_nonneg (sub_nonneg.mpr hc.le) ht) sp.le
    let A := {z : ℝ × ℝ | t<z.1 ∧ c*t<r*z.1+s*z.2}
    have den : 0<μ.real (Ioi t) := by
      rw [upper]; have h := inc (show t<t+1 by linarith); have h' := cdf_le_one μ (t+1); linarith
    have hi : (μ.prod μ).real A ≤ μ.real (Ioi t) := by
      have sub : A ⊆ Ioi t ×ˢ (univ : Set ℝ) := fun z h => ⟨h.1,mem_univ _⟩
      simpa [measureReal_prod_prod] using (measureReal_mono (μ := μ.prod μ) sub)
    have lo : μ.real (Ioi t)*μ.real (Ioi (-u)) ≤ (μ.prod μ).real A := by
      rw [← measureReal_prod_prod]; apply measureReal_mono _ (measure_ne_top _ _)
      intro z hz; refine ⟨hz.1,?_⟩
      have eq : u*s=(r-c)*t := div_mul_cancel₀ _ sp.ne'
      have h₁ := mul_lt_mul_of_pos_left (show t<z.1 from hz.1) hr.1
      have h₂ := mul_lt_mul_of_pos_left (show -u<z.2 from hz.2) sp; linarith only [eq,h₁,h₂]
    have loss : 1-T t ≤ μ.real (Ioi u) := by
      change 1-(μ.prod μ).real A/μ.real (Ioi t)≤_; rw [upper (-u),cdf_gaussianReal_neg] at lo
      rw [upper u]; apply sub_le_sub_left; exact (le_div_iff₀ den).mpr (by linarith only [lo])
    have gauss := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gaussianReal_Ioi_le_half_exp up)
    rw [ENNReal.toReal_ofReal (by positivity)] at gauss
    exact ⟨sub_nonneg.mpr ((div_le_one den).mpr hi),loss.trans gauss⟩
  refine ⟨bound,?_⟩
  have grow : Tendsto (fun t : ℝ => (r-c)*t/s) atTop atTop :=
    (tendsto_id.const_mul_atTop (sub_pos.mpr hc)).atTop_div_const sp
  have sq := (tendsto_pow_atTop (show (2:ℕ)≠0 by decide)).comp grow
  have g := sq.atTop_div_const (by norm_num : (0:ℝ)<2)
  have decay := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp g)).div_const 2
  have d : Tendsto (fun t : ℝ => exp (-(((r-c)*t/s)^2)/2)/2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Pi.neg_apply,neg_div,div_zero,zero_div] using decay
  have lower : Tendsto (fun t : ℝ => 1-exp (-(((r-c)*t/s)^2)/2)/2) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht; linarith only [(bound t ht).2]
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht; linarith only [(bound t ht).1]

end MathlibExt.Complexity
