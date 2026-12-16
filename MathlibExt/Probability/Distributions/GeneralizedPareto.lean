/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.HellySelection
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The generalized Pareto distribution, including its finite endpoint -/

public section

open Filter ProbabilityTheory Real Set
open scoped Topology

namespace WantedExt.Probability.GeneralizedPareto

/-- **Generalized Pareto distribution function.** For real shape $\xi$ and scale $\beta>0$,
there is a nondecreasing right-continuous distribution function $H$ with limits zero and one
at the two infinities and values in $[0,1]$. It vanishes for $y<0$. For $y\ge0$ it equals
$1-\exp(-y/\beta)$ when $\xi=0$, and $1-(1+\xi y/\beta)^{-1/\xi}$ when $\xi\ne0$ and
$1+\xi y/\beta>0$. For $\xi<0$ it equals one on $[-\beta/\xi,\infty)$, including the endpoint.

Sources:
- *QRM Tutorial*, *Extreme value theory*, [§5.2.1, Definition 5.12, slide 21](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=21).
- R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008),
  [slide 15](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=7),
  for the excess model with a location and a scale. -/
noncomputable def generalizedParetoDistributionFunction (ξ β : ℝ) (hβ : 0 < β) :
    { H : StieltjesFunction ℝ //
      ProbabilityTheory.IsDistributionFunction H ∧
      (∀ y : ℝ, H y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y : ℝ, y < 0 → H y = 0) ∧
      (∀ y : ℝ, 0 ≤ y → ξ = 0 → H y = 1 - Real.exp (-y / β)) ∧
      (∀ y : ℝ, 0 ≤ y → ξ ≠ 0 → 0 < 1 + ξ * y / β →
        H y = 1 - Real.rpow (1 + ξ * y / β) (-1 / ξ)) ∧
      (∀ y : ℝ, ξ < 0 → -β / ξ ≤ y → H y = 1) } := by
  by_cases hξ : ξ = 0
  · subst ξ
    let μ := expMeasure β⁻¹
    have hd : IsDistributionFunction (cdf μ) := ⟨tendsto_cdf_atBot μ, tendsto_cdf_atTop μ⟩
    refine ⟨cdf μ, hd, hd.mem_Icc, ?_, ?_, by simp, by simp⟩
    · intro y hy
      simp [μ, cdf_expMeasure_eq (inv_pos.mpr hβ), not_le.mpr hy]
    · intro y hy _
      simp [μ, cdf_expMeasure_eq (inv_pos.mpr hβ), hy, div_eq_mul_inv, mul_comm]
  let t := fun y : ℝ ↦ max y 0 / β
  let u := fun y : ℝ ↦ max (1 + ξ * t y) 0
  let tail := fun y ↦ (u y) ^ (-1 / ξ)
  have ht : Monotone t := (monotone_id.max monotone_const).div_const hβ.le
  have ht₀ (y) : 0 ≤ t y := div_nonneg (le_max_right ..) hβ.le
  have hu₀ (y) : 0 ≤ u y := le_max_right ..
  have hupos (h : 0 < ξ) (y) : 0 < u y := by
    exact (show 0 < 1 + ξ * t y by linarith [mul_nonneg h.le (ht₀ y)]).trans_le (le_max_left ..)
  have huend {y} (h : ξ < 0) (hy : -β / ξ ≤ y) : u y = 0 := by
    have hy₀ : 0 ≤ y := (div_pos_of_neg_of_neg (neg_lt_zero.mpr hβ) h).le.trans hy
    have he := (div_le_iff_of_neg h).mp hy
    apply max_eq_right; dsimp only [t]; rw [max_eq_left hy₀, ← mul_div_assoc]
    have : ξ * y / β ≤ -1 := (div_le_iff₀ hβ).mpr (by linarith [mul_comm y ξ])
    linarith
  have hmono : Antitone tail := by
    intro x y hxy
    rcases lt_or_gt_of_ne hξ with hn | hp
    · exact rpow_le_rpow (hu₀ y) (max_le_max_right _ (by
        linarith [mul_le_mul_of_nonpos_left (ht hxy) hn.le]))
        (div_pos_of_neg_of_neg (by norm_num) hn).le
    · exact rpow_le_rpow_of_nonpos (hupos hp x) (max_le_max_right _ (by
        linarith [mul_le_mul_of_nonneg_left (ht hxy) hp.le]))
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
  have htc : Continuous t := by dsimp [t]; fun_prop
  have huc : Continuous u := by dsimp [u]; fun_prop
  have hcont : Continuous tail := by
    apply huc.rpow_const; intro y
    rcases lt_or_gt_of_ne hξ with hn | hp
    · exact Or.inr (div_pos_of_neg_of_neg (by norm_num) hn).le
    · exact Or.inl (hupos hp y).ne'
  let H : StieltjesFunction ℝ := ⟨fun y ↦ 1 - tail y, fun _ _ h ↦ sub_le_sub_left (hmono h) _,
    fun _ ↦ (continuous_const.sub hcont).continuousAt.continuousWithinAt⟩
  have left (y) (hy : y ≤ 0) : H y = 0 := by
    change 1 - tail y = 0; simp [tail, t, u, max_eq_right hy]
  have right (y) (hn : ξ < 0) (hy : -β / ξ ≤ y) : H y = 1 := by
    change 1 - tail y = 1
    simp [tail, huend hn hy, zero_rpow (div_ne_zero (show (-1 : ℝ) ≠ 0 by norm_num) hn.ne)]
  have hd : ProbabilityTheory.IsDistributionFunction H := by
    constructor
    · apply tendsto_const_nhds.congr'; filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
      exact (left _ hy).symm
    · have htt : Tendsto t atTop atTop := Tendsto.atTop_div_const hβ
          (tendsto_atTop_mono (fun y ↦ le_max_left y 0) tendsto_id)
      rcases lt_or_gt_of_ne hξ with hn | hp
      · apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (-β / ξ)] with y hy
        exact (right _ hn hy).symm
      · have huu : Tendsto u atTop atTop := tendsto_atTop_mono (fun y ↦
          (show ξ * t y ≤ 1 + ξ * t y by linarith).trans (le_max_left ..)) (htt.const_mul_atTop hp)
        change Tendsto (fun y ↦ 1 - tail y) atTop (𝓝 1)
        simpa only [tail, neg_div, sub_zero,
          Function.comp_def] using
          ((tendsto_rpow_neg_atTop (one_div_pos.mpr hp)).comp huu).const_sub 1
  refine ⟨H, hd, hd.mem_Icc, fun y hy ↦ left y hy.le, by simp [hξ], ?_, right⟩
  intro y hy _ hp; change 1 - tail y = _
  simp [tail, u, t, max_eq_left hy, ← mul_div_assoc, max_eq_left hp.le]

end WantedExt.Probability.GeneralizedPareto
