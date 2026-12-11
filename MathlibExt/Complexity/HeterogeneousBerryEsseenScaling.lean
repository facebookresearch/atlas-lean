/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen
public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset Set Real MeasureTheory ProbabilityTheory
open MathlibExt.Probability.BerryEsseenWanted

/-- **A finite heterogeneous sum admits a Berry–Esseen bound without standardization.**
For independent measurable real summands of finite third moment write $m$ for their
summed means, $v>0$ for their summed variances, and $b$ for the sum of the centered absolute
third moments. At every threshold the sum's cdf differs from the cdf of $N(m,v)$ by at most
$42b/(\sqrt v)^3$. No common distribution of the summands is assumed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.17, p. 136, asks to remove centering and unit-sum-variance
assumptions with a universal constant. The arbitrary finite-index-set form for measurable
independent real variables, with explicit admissible constant 42 from the standardized bound, is
proved here; the exercise is not credited with that value. -/
theorem heterogeneous_berry_esseen_scaling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (s : Finset ℕ) (mom : ∀ i ∈ s, MemLp (X i) 3 P) (hv : 0 < ∑ i ∈ s, Var[X i; P]) :
    let m := fun i => ∫ ω,X i ω ∂P
    let v := ∑ i∈s,Var[X i; P]
    let b := ∑ i∈s, ∫ ω, |X i ω-m i|^3 ∂P
    ∀ t : ℝ, |P.real {ω | ∑ i∈s,X i ω ≤ t}-cdf (gaussianReal (∑ i∈s,m i) v.toNNReal) t| ≤
      42*b/(sqrt v)^3 := by
  intro m v b t
  let σ := sqrt v; have pos : 0 < σ := sqrt_pos.mpr hv
  have sqσ : σ^2=v := sq_sqrt hv.le
  let Y := fun i ω => (X i ω-m i)/σ
  have my i : Measurable (Y i) := ((meas i).sub_const _).div_const _
  have iy : iIndepFun Y P := ind.comp (fun i z => (z-m i)/σ)
    (fun i => (measurable_id.sub_const _).div_const _)
  have mem i (hi : i∈s) : MemLp (Y i) 3 P := by
    have h := ((mom i hi).sub (memLp_const (m i))).const_mul σ⁻¹
    simpa only [Y,div_eq_inv_mul,Pi.sub_apply] using h
  have zero i (hi : i∈s) : (∫ ω,Y i ω ∂P)=0 := by
    dsimp [Y]
    rw [integral_div,integral_sub ((mom i hi).integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul,sub_self,zero_div]
  have var i : (∫ ω,(Y i ω)^2 ∂P)=Var[X i; P]/σ^2 := by
    dsimp only [Y]; simp_rw [div_pow,integral_div]; rw [variance_eq_integral (meas i).aemeasurable]
  have unit : (∑ i∈s,∫ ω,(Y i ω)^2 ∂P)=1 := by
    simp_rw [var,←sum_div]; change v/σ^2=1; rw [sqσ,div_self hv.ne']
  have third i : (∫ ω,|Y i ω|^3 ∂P)=(∫ ω,|X i ω-m i|^3 ∂P)/σ^3 := by
    dsimp only [Y]; simp_rw [abs_div,abs_of_pos pos,div_pow,integral_div]
  have budget : (∑ i∈s,∫ ω,|Y i ω|^3 ∂P)=b/σ^3 := by simp_rw [third,←sum_div]; rfl
  have bpos : 0 ≤ b := sum_nonneg fun i _ => integral_nonneg fun ω => pow_nonneg (abs_nonneg _) _
  have h := berry_esseen_finsetSum_gaussian my iy mem zero unit
    (div_nonneg bpos (pow_nonneg pos.le _)) budget.le
    ((t-∑ i∈s,m i)/σ)
  have event : {ω | ∑ i∈s,Y i ω ≤ (t-∑ i∈s,m i)/σ}={ω | ∑ i∈s,X i ω ≤ t} := by
    ext ω; change (∑ i∈s,(X i ω-m i)/σ) ≤ (t-∑ i∈s,m i)/σ ↔ _
    rw [←sum_div,sum_sub_distrib,div_le_div_iff_of_pos_right pos,sub_le_sub_iff_right]; rfl
  rw [event,←cdf_eq_real] at h
  have nz : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  rw [cdf_gaussianReal_eq_std _ _ nz, Real.coe_toNNReal _ hv.le, mul_div_assoc]
  exact h

end MathlibExt.Probability
