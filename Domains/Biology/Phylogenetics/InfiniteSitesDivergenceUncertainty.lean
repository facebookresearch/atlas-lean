/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The infinite-sites plot under a strict molecular clock

On a rooted tree with contemporaneous tips, the height of an internal node in substitutions
is the sum of branch lengths from that node to a tip. A single clock rate multiplies every
branch duration, so the height is the rate times the node age. We work at the infinite-sites
limit, where the substitution heights are known, not with an asymptotic sampling theorem.

The root-age distribution below is the *limiting posterior*, not the fossil prior. With an
unknown rate, conditioning its joint prior with the ages on the observed heights can change this
distribution. No exact common slope is asserted for branch-specific rates at finitely many loci.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Phylogenetics

/-- **Equal-tailed 95% interval width.** For a real measure $\nu$, subtract its lower generalized
inverse CDF at $1/40$ from that at $39/40$. For a probability law these are its posterior
2.5% and 97.5% quantiles; the width may vanish for a law with atoms.

Sources: dos Reis et al., *Using Phylogenomic Data to Explore the Effects of Relaxed Clocks and
Calibration Strategies on Divergence Time Estimation* (2018), “Effect of Genome-Scale Data”,
<https://doi.org/10.1093/sysbio/syy001>. -/
noncomputable def equalTailedWidth95 (ν : Measure ℝ) : ℝ :=
  cdfQuantile ν (39 / 40) - cdfQuantile ν (1 / 40)

private theorem scaledQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {c p : ℝ}
    (hc : 0 < c) (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile (μ.map (fun ω ↦ c * X ω)) p = c * cdfQuantile (μ.map X) p := by
  have hY : AEMeasurable (fun ω ↦ c * X ω) μ := aemeasurable_const.mul hX
  letI := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  letI := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have hF (x : ℝ) : cdf (μ.map (fun ω ↦ c * X ω)) x = cdf (μ.map X) (x / c) := by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply_of_aemeasurable hY measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable hX measurableSet_Iic]
    congr 1
    ext ω
    change c * X ω ≤ x ↔ X ω ≤ x / c
    rw [mul_comm c, le_div_iff₀ hc]
  apply le_antisymm
  · apply (cdfQuantile_le_iff _ hp).2
    rw [hF, mul_comm c, mul_div_cancel_right₀ _ hc.ne']
    exact cdfQuantile_mem _ hp
  · rw [mul_comm c, ← le_div_iff₀ hc, cdfQuantile_le_iff _ hp, ← hF]
    exact cdfQuantile_mem _ hp

/-- **The strict-clock infinite-sites plot.** Let $\mu$ be a posterior probability measure on a
measurable space of draws, and choose a root among any family of internal nodes. Suppose every
observed node-to-tip substitution height $d_v$ is positive. Almost surely there is a common
positive rate $r$ (given as a function of the draw) with $r t_v=d_v$ simultaneously at every
node. Assume only that the root age $T$ is integrable. Then almost surely $T>0$ and all ages
lie on the ray $t_v=c_v T$, where $c_v=d_v/d_{\rm root}$. The root mean is positive. For each
node its mean and its equal-tailed 95% width are $c_v$ times their root counterparts; hence
its width is its mean times the common slope $w(T)/\mathbb E[T]$. This concerns the posterior
with exactly known heights; it does not identify the posterior with a calibration prior.

Sources: Yang and Rannala, *Bayesian Estimation of Species Divergence Times Under a Molecular
Clock Using Multiple Fossil Calibrations with Soft Bounds* (2006), infinite-sequence analysis,
<https://doi.org/10.1093/molbev/msj024>; Rannala and Yang (2007), pp. 457–458,
<https://doi.org/10.1080/10635150701420643>; dos Reis et al. (2018), “Effect of Genome-Scale
Data”, <https://doi.org/10.1093/sysbio/syy001>. The equal-tailed formula is derived here. -/
theorem strictClock_infiniteSites {Ω V : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (root : V) (d : V → ℝ) (rate : Ω → ℝ) (age : V → Ω → ℝ)
    (hd : ∀ v, 0 < d v)
    (hclock : ∀ᵐ ω ∂μ, 0 < rate ω ∧ ∀ v, rate ω * age v ω = d v)
    (hT : Integrable (age root) μ) :
    (∀ᵐ ω ∂μ, 0 < age root ω ∧ ∀ v, age v ω = d v / d root * age root ω) ∧
      0 < ∫ ω, age root ω ∂μ ∧
      ∀ v, (∫ ω, age v ω ∂μ) = d v / d root * ∫ ω, age root ω ∂μ ∧
        equalTailedWidth95 (μ.map (age v)) = d v / d root * equalTailedWidth95 (μ.map (age root)) ∧
        equalTailedWidth95 (μ.map (age v)) =
          (equalTailedWidth95 (μ.map (age root)) / (∫ ω, age root ω ∂μ)) * ∫ ω, age v ω ∂μ := by
  have hray : ∀ᵐ ω ∂μ, 0 < age root ω ∧ ∀ v, age v ω = d v / d root * age root ω := by
    filter_upwards [hclock] with ω hω
    obtain ⟨hr, h⟩ := hω
    constructor
    · exact (mul_pos_iff_of_pos_left hr).mp ((h root).symm ▸ hd root)
    · intro v
      rw [div_mul_eq_mul_div, eq_div_iff (hd root).ne', ← h root, ← h v]
      ring
  have hpos := hray.mono fun _ h ↦ h.1
  have hn : 0 ≤ᵐ[μ] age root := hpos.mono fun _ h ↦ h.le
  have hmean : 0 < ∫ ω, age root ω ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun hz ↦ ?_
    have he := (integral_eq_zero_iff_of_nonneg_ae hn hT).mp hz.symm
    obtain ⟨ω, hp, heq⟩ := (hpos.and he).exists
    exact hp.ne' heq
  refine ⟨hray, hmean, fun v ↦ ?_⟩
  let c := d v / d root
  have hc : 0 < c := div_pos (hd v) (hd root)
  have he : age v =ᵐ[μ] fun ω ↦ c * age root ω := hray.mono fun _ h ↦ h.2 v
  have hm : (∫ ω, age v ω ∂μ) = c * ∫ ω, age root ω ∂μ :=
    (integral_congr_ae he).trans (integral_const_mul _ _)
  have hw : equalTailedWidth95 (μ.map (age v)) = c * equalTailedWidth95 (μ.map (age root)) := by
    rw [Measure.map_congr he]
    unfold equalTailedWidth95
    rw [scaledQuantile μ hT.aemeasurable hc (by norm_num : (39 / 40 : ℝ) ∈ Ioo 0 1),
      scaledQuantile μ hT.aemeasurable hc (by norm_num : (1 / 40 : ℝ) ∈ Ioo 0 1), mul_sub]
  refine ⟨hm, hw, ?_⟩
  rw [hw, hm, ← mul_assoc, mul_comm _ c, mul_assoc, div_mul_cancel₀ _ hmean.ne']

/-- **Positive residual slope.** For a real posterior probability law with a continuous CDF and
positive mean, the equal-tailed 95% width is strictly positive, as is its ratio to that mean.

Sources: dos Reis et al. (2018), “Effect of Genome-Scale Data”,
<https://doi.org/10.1093/sysbio/syy001>. The continuity criterion is derived here. -/
theorem strictClock_slope_pos (ν : ProbabilityMeasure ℝ) (h : Continuous (cdf (ν : Measure ℝ)))
    (hm : 0 < ∫ t, t ∂(ν : Measure ℝ)) :
    0 < equalTailedWidth95 ν ∧ 0 < equalTailedWidth95 ν / (∫ t, t ∂(ν : Measure ℝ)) := by
  have hl : (1 / 40 : ℝ) ∈ Ioo 0 1 := by norm_num [Set.mem_Ioo]
  have hu : (39 / 40 : ℝ) ∈ Ioo 0 1 := by norm_num [Set.mem_Ioo]
  have hw : 0 < equalTailedWidth95 ν := by
    refine sub_pos.mpr ((cdfQuantile_monoOn _ hl hu (by norm_num)).lt_of_ne fun he ↦ ?_)
    have hh := congrArg (cdf (ν : Measure ℝ)) he
    rw [cdf_cdfQuantile_eq_of_continuous _ hl h, cdf_cdfQuantile_eq_of_continuous _ hu h] at hh
    norm_num at hh
  exact ⟨hw, div_pos hw hm⟩

/-- **Residual variance on the age ray.** Under a posterior probability measure on a measurable
space, suppose the root age $T$ has a finite second moment and is not almost surely constant.
If the node age $Y=cT$ almost surely for a fixed positive height ratio $c$, then its variance
is $c^2\operatorname{Var}(T)$ and is strictly positive.

Sources: Yang and Rannala (2006), infinite-sequence analysis,
<https://doi.org/10.1093/molbev/msj024>; dos Reis et al. (2018), “Effect of Genome-Scale
Data”, <https://doi.org/10.1093/sysbio/syy001>. The variance formula is derived here. -/
theorem strictClock_variance_pos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T Y : Ω → ℝ} {c : ℝ} (hc : 0 < c) (hT : MemLp T 2 μ)
    (hn : ∀ t : ℝ, ¬ T =ᵐ[μ] fun _ ↦ t) (hY : Y =ᵐ[μ] fun ω ↦ c * T ω) :
    variance Y μ = c ^ 2 * variance T μ ∧ 0 < variance Y μ := by
  have hv := (variance_congr hY).trans (variance_const_mul c T μ)
  refine ⟨hv, ?_⟩
  rw [hv]
  refine mul_pos (sq_pos_of_pos hc) (lt_of_le_of_ne (variance_nonneg _ _) ?_)
  exact fun he ↦ hn _ (ae_eq_integral_of_variance_eq_zero hT he.symm)

end Phylogenetics
