/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.SuperFrechetCDF

/-!
# Tests for distribution functions of super-Fréchet laws

`DomainsTest.Economics.SuperFrechetCDF.squared_cdf_properties` applies
`ProbabilityTheory.superFrechetClass_cdf` to the law of the square of a Fréchet variable.
It derives the square-root inverse and CDF formula from the universal inverse clause,
checks strict CDF bounds and strict increase at positive arguments, obtains weak and strict
midpoint concavity inequalities at distinct positive arguments, and derives the right limit
of a bounded transform of the inverse.

## Main results

* `DomainsTest.Economics.SuperFrechetCDF.squared_cdf_properties`: the square-root inverse,
  CDF formula, strict bounds and increase, weak and strict midpoint concavity, and a
  right-limit corollary for the squared law.

Source: Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of
heavy-tailed distributions", ASTIN Bulletin (2026), Section 4, the characterization after
Definition 4 used in the proof of Theorem 2, https://doi.org/10.1017/asb.2025.10053.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace DomainsTest.Economics.SuperFrechetCDF

private theorem squared_cdf_properties (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hp : ∀ x : ℝ, 0 < x → cdf ν x = Real.exp (-1 / x))
    (hz : ∀ x : ℝ, x ≤ 0 → cdf ν x = 0) :
    let μ := ν.map (fun y : ℝ => y ^ 2)
    let g : ℝ → ℝ := fun x => 1 / (-Real.log (cdf μ x))
    (∀ x : ℝ, 0 < x → g x = Real.sqrt x ∧
      cdf μ x = Real.exp (-1 / Real.sqrt x)) ∧
      (0 < cdf μ 1 ∧ cdf μ 9 < 1) ∧
      g 1 < g 9 ∧
      ((g 1 + g 9) / 2 ≤ g 5 ∧ (g 1 + g 9) / 2 < g 5) ∧
      Tendsto (fun x => g x / (1 + g x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let f : ℝ → ℝ := fun y => y ^ 2
  let μ := ν.map f
  let g : ℝ → ℝ := fun x => 1 / (-Real.log (cdf μ x))
  have hm : Measurable f := measurable_id.pow_const 2
  have hl : HasLaw f μ ν := hasLaw_map hm.aemeasurable
  have hμp : IsProbabilityMeasure μ := hl.isProbabilityMeasure_iff.mp inferInstance
  have hs : StrictMonoOn f (Set.Ici 0) :=
    fun _ hx _ hy hxy => (sq_lt_sq₀ hx hy).mpr hxy
  have hc : ConvexOn ℝ (Set.Ici 0) f := convexOn_pow 2
  have hn : ∀ y : ℝ, 0 ≤ y → 0 ≤ f y := fun y _ => sq_nonneg y
  have h0 : f 0 = 0 := by simp [f]
  have hμ : μ ∈ superFrechetClass := ⟨hμp, ν, f, inferInstance, hp, hz, hs, hc, hn, h0, hl⟩
  have h := superFrechetClass_cdf hμ
  have hg : ∀ x : ℝ, 0 < x → g x = Real.sqrt x := by
    intro x hx
    have he := h.2.1 ν f inferInstance hp hz hs hc hn h0 hl x hx
    have hex : ∃ y ∈ Set.Ici 0, f y = x :=
      ⟨Real.sqrt x, Real.sqrt_nonneg x, Real.sq_sqrt hx.le⟩
    have hinv : Function.invFunOn f (Set.Ici 0) x = Real.sqrt x :=
      hs.injOn (Function.invFunOn_mem hex) (Real.sqrt_nonneg x)
        ((Function.invFunOn_eq hex).trans (Real.sq_sqrt hx.le).symm)
    exact he.trans hinv
  refine ⟨?_, ⟨(h.1 1 (by norm_num)).1, (h.1 9 (by norm_num)).2⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    refine ⟨hg x hx, ?_⟩
    have hb := h.1 x hx
    have hlogneg := Real.log_neg hb.1 hb.2
    have he := (div_eq_iff (neg_ne_zero.mpr hlogneg.ne)).mp (hg x hx)
    have hlog : Real.log (cdf μ x) = -1 / Real.sqrt x := by
      apply (eq_div_iff (Real.sqrt_pos.mpr hx).ne').mpr
      nlinarith [he]
    rw [← hlog, Real.exp_log hb.1]
  · exact h.2.2.1 (by norm_num) (by norm_num) (by norm_num)
  · have hconc : ConcaveOn ℝ (Set.Ioi 0) g := h.2.2.2.1
    have hj : (1 / 2 : ℝ) • g 1 + (1 / 2 : ℝ) • g 9 ≤
        g ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (9 : ℝ)) :=
      hconc.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [smul_eq_mul] at hj
    change (g 1 + g 9) / 2 ≤ g 5
    linarith [hj]
  · change (g 1 + g 9) / 2 < g 5
    rw [hg 1 (by norm_num), hg 9 (by norm_num), hg 5 (by norm_num)]
    have h9 : Real.sqrt 9 = 3 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num [h9]
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)
  · have ht := h.2.2.2.2
    simpa only [add_zero, zero_div, Pi.div_def, g, μ, f] using
      ht.div (tendsto_const_nhds.add ht) (by norm_num : (1 : ℝ) + 0 ≠ 0)

end DomainsTest.Economics.SuperFrechetCDF
