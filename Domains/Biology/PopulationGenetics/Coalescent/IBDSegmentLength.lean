/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity
import Domains.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaLIntegral

/-!
# IBD segment length distribution in a constant-size population

Two haploid genomes are sampled from a population of constant haploid size `N_e > 0`, with time
measured continuously in generations. Following Palamara, Lencz, Darvasi and Pe'er (2012, Material
and Methods), this file derives the law of the genetic length (in cM) of the segment that the two
genomes share identical by descent around a site, the law of the length of a shared segment, and
the closed-form estimate of `N_e` from the fraction of the genome shared through long segments.

Time is in generations, not in coalescent units, and genetic lengths are in centimorgans (cM).
`N_e` counts haploid genomes, `2N` for a diploid population of `N` individuals: it is the time
scale of the coalescent, the `2N = M` of `Kingman.lean`. For the Kingman coalescent of a pair run
in generations, the time to the most recent common ancestor is `N_e * T₂` for the holding time
`T₂ ~ Exp(1)`, which is exponential with mean `N_e` (`RecentEffectiveSizeIBD.hasLaw_mul_T_two`);
`hasLaw_spanningLengthLaw_of_kingmanTimes` applies the results below to it.

The model at a site, on a probability space `(Ω, P)`: the time `t` to the most recent common
ancestor has the exponential law `expMeasure N_e⁻¹`, of density `N_e⁻¹ * exp (-t / N_e)` on
`t ≥ 0`, and given `t` the length `L` of the shared segment spanning the site has the Erlang-2 law
of rate `t / 50` per cM (`spanningLengthKernel`). In Lean: `HasLaw t (expMeasure N_e⁻¹) P` and
`HasCondDistrib L t spanningLengthKernel P`.

* **Two exponential distances.** If, given `t`, the distances `D₁` and `D₂` from the site to the
  first recombination on either side are independent and exponential of rate `t / 50` per cM
  (the kernel `recombinationDistanceKernel ×ₖ recombinationDistanceKernel`), then given `t` their
  sum `D₁ + D₂` has the Erlang-2 law of rate `t / 50`
  (`hasCondDistrib_add_of_recombinationDistance`).
* **Length spanning a site.** `L` has the law `spanningLengthLaw N_e`, the mixture over `t` of the
  Erlang-2 laws (`hasLaw_spanningLengthLaw`). It has the density
  `p(l) = 100 * N_e ^ 2 * l / (50 + l * N_e) ^ 3` on `l ≥ 0`, and `0` on `l < 0`
  (`spanningLengthLaw_eq_withDensity`). For `0 ≤ u ≤ v`, `P(L ∈ [u, v]) = ∫_u^v p(l) dl`, which is
  `100 * N_e ^ 2 * (v - u) * (25 * (u + v) + u * v * N_e)` divided by
  `(50 + u * N_e) ^ 2 * (50 + v * N_e) ^ 2` (`spanningLengthLaw_real_Icc`,
  `integral_spanningDensity`); for `0 ≤ u`, `P(L ≥ u) = ∫_u^∞ p(l) dl`, which is
  `100 * (25 + N_e * u) / (50 + N_e * u) ^ 2`, equal to `1` at `u = 0`
  (`spanningLengthLaw_real_Ici`, `integral_Ioi_spanningDensity`).
* **Expected fraction of the genome.** For a finite nonempty set `Γ` of sites, each under the
  model with its own time and spanning length (no independence between sites is assumed), the
  expected fraction of the sites of `Γ` whose spanning length lies in a measurable set `S` is
  `spanningLengthLaw N_e S` (`integral_fraction_eq_spanningLengthLaw`). By linearity of
  expectation, the expected fraction of sites spanned by shared segments with length in `[u, v]`,
  or in `[u, ∞)`, is the interval, or tail, probability above.
* **Length of a segment.** A site falls in a segment with probability proportional to the
  segment's length, so the segment length law `segmentLengthLaw N_e` is defined as the spanning
  law size-biased by `l⁻¹`, normalized by `∫ x⁻¹ d(spanningLengthLaw N_e)(x) = N_e / 50`
  (`integral_inv_spanningLengthLaw`). Conversely, its length-biased version, of density
  `l / ∫ x d(segmentLengthLaw N_e)(x)` with respect to it, is the spanning law, and no other
  probability law `ν` with `ν (-∞, 0] = 0` has this property (`withDensity_segmentLengthLaw`,
  `eq_segmentLengthLaw_of_withDensity_eq`). It has the density
  `2 * 50 ^ 2 * N_e / (50 + l * N_e) ^ 3` on `l ≥ 0`, and `0` on `l < 0`
  (`segmentLengthLaw_eq_withDensity`), and mean `50 / N_e` (`integral_id_segmentLengthLaw`). For
  `0 ≤ u ≤ v`, `P(s ∈ [u, v]) = 50 ^ 2 * ((50 + N_e * u) ^ (-2) - (50 + N_e * v) ^ (-2))`
  (`segmentLengthLaw_real_Icc`). For `0 ≤ u < v`, the conditional mean is
  `E[s | s ∈ [u, v]] = (50 * v + 2 * u * (25 + N_e * v)) / (100 + N_e * (u + v))`
  (`integral_cond_segmentLengthLaw_Icc`); for `u = v` the event has probability `0`. For
  `0 ≤ u`, the case `v = ∞` reads `E[s | s ≥ u] = 50 / N_e + 2 * u`
  (`integral_cond_segmentLengthLaw_Ici`).
* **Estimator.** For `u > 0`, `0 < 100 * (25 + N_e * u) / (50 + N_e * u) ^ 2 < 1`, and the equation
  `p̂ = 100 * (25 + N_e * u) / (50 + N_e * u) ^ 2` holds exactly when `N_e` is
  `populationSizeEstimate u p̂ = 50 * (1 - p̂ + √(1 - p̂)) / (u * p̂)` (`spanningTail_eq_iff`).
  For `0 < p̂ < 1` this estimate is positive and solves the equation (`populationSizeEstimate_pos`,
  `spanningTail_populationSizeEstimate`). At `u = 0` the right side of the equation is `1` for
  every `N_e`.

## Main results

* `ibdSegmentLength_constantSize`: all of the above.

## References

* P. F. Palamara, T. Lencz, A. Darvasi and I. Pe'er, *Length distributions of identity by descent
  reveal fine-scale demographic history*, Am. J. Hum. Genet. 91 (2012), 809–822, Material and
  Methods, equations (3), (4), (9)–(13), (19), (20) and Appendix B,
  <https://doi.org/10.1016/j.ajhg.2012.08.030>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.IBDSegmentLength

universe u v

/-! ### The model -/

/-- **Recombination distance kernel of an IBD pair.** Given the time `t` (in generations) to the
most recent common ancestor of two haplotypes at a site, the law of the genetic distance (in cM)
from the site to the first recombination on one side: for `t > 0` the exponential law
`expMeasure (t / 50)` of rate `t / 50` per cM. For `t ≤ 0` the kernel is the Dirac mass at `0`, a
convention. -/
def recombinationDistanceKernel : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ)))
    ((Kernel.const ℝ volume).withDensity fun t x => exponentialPDF (t / 50) x)
    (Kernel.const ℝ (Measure.dirac 0))

/-- **Erlang-2 kernel of IBD spanning segment lengths.** Given the time `t` (in generations) to the
most recent common ancestor of two haplotypes at a site, the law of the genetic length (in cM) of
the shared segment spanning the site: for `t > 0` the Erlang-2 law `gammaMeasure 2 (t / 50)`, of
shape `2` and rate `t / 50` per cM. For `t ≤ 0` the kernel is the Dirac mass at `0`, a
convention. -/
def spanningLengthKernel : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ)))
    ((Kernel.const ℝ volume).withDensity fun t x => gammaPDF 2 (t / 50) x)
    (Kernel.const ℝ (Measure.dirac 0))

-- The gamma densities with rate `t / 50` are jointly measurable in `(t, x)`.
private lemma measurable_gammaPDF_div (a : ℝ) :
    Measurable (Function.uncurry fun t x : ℝ => gammaPDF a (t / 50) x) := by
  unfold Function.uncurry gammaPDF gammaPDFReal
  refine Measurable.ennreal_ofReal (Measurable.ite ?_ (by fun_prop) measurable_const)
  exact measurableSet_le measurable_const measurable_snd

theorem recombinationDistanceKernel_apply_of_pos {t : ℝ} (ht : 0 < t) :
    recombinationDistanceKernel t = expMeasure (t / 50) := by
  rw [recombinationDistanceKernel, Kernel.piecewise_apply, ite_eq_left (show t ∈ Ioi 0 from ht),
    Kernel.withDensity_apply _ (show Measurable (Function.uncurry fun t x : ℝ =>
      exponentialPDF (t / 50) x) from measurable_gammaPDF_div 1), Kernel.const_apply]
  rfl

theorem recombinationDistanceKernel_apply_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    recombinationDistanceKernel t = Measure.dirac 0 := by
  rw [recombinationDistanceKernel, Kernel.piecewise_apply,
    ite_eq_right (show t ∉ Ioi 0 from not_lt.2 ht), Kernel.const_apply]

theorem spanningLengthKernel_apply_of_pos {t : ℝ} (ht : 0 < t) :
    spanningLengthKernel t = gammaMeasure 2 (t / 50) := by
  rw [spanningLengthKernel, Kernel.piecewise_apply, ite_eq_left (show t ∈ Ioi 0 from ht),
    Kernel.withDensity_apply _ (measurable_gammaPDF_div 2), Kernel.const_apply]
  rfl

theorem spanningLengthKernel_apply_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    spanningLengthKernel t = Measure.dirac 0 := by
  rw [spanningLengthKernel, Kernel.piecewise_apply, ite_eq_right (show t ∉ Ioi 0 from not_lt.2 ht),
    Kernel.const_apply]

instance : IsMarkovKernel recombinationDistanceKernel :=
  ⟨fun t => by
    rcases lt_or_ge 0 t with ht | ht
    · rw [recombinationDistanceKernel_apply_of_pos ht]
      exact isProbabilityMeasure_expMeasure (by positivity)
    · rw [recombinationDistanceKernel_apply_of_nonpos ht]
      infer_instance⟩

instance : IsMarkovKernel spanningLengthKernel :=
  ⟨fun t => by
    rcases lt_or_ge 0 t with ht | ht
    · rw [spanningLengthKernel_apply_of_pos ht]
      exact isProbabilityMeasure_gammaMeasure two_pos (by positivity)
    · rw [spanningLengthKernel_apply_of_nonpos ht]
      infer_instance⟩

/-! ### Two exponential distances make an Erlang-2 length -/

-- The convolution integrand of two exponential densities of rate `r > 0`.
private lemma exponentialPDF_mul_exponentialPDF {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    gammaPDF 1 r y * gammaPDF 1 r (-y + x) =
      (Icc 0 x).indicator (fun _ => ENNReal.ofReal (r ^ 2 * Real.exp (-(r * x)))) y := by
  change exponentialPDF r y * exponentialPDF r (-y + x) = _
  rw [exponentialPDF_eq, exponentialPDF_eq]
  by_cases hy : 0 ≤ y
  · by_cases hxy : y ≤ x
    · rw [ite_eq_left hy, ite_eq_left (show 0 ≤ -y + x by linarith),
        indicator_of_mem (show y ∈ Icc 0 x from ⟨hy, hxy⟩), ← ENNReal.ofReal_mul (by positivity),
        mul_mul_mul_comm, ← Real.exp_add, ← sq,
        show -(r * y) + -(r * (-y + x)) = -(r * x) by ring]
    · rw [ite_eq_right (show ¬0 ≤ -y + x by linarith), ENNReal.ofReal_zero, mul_zero,
        indicator_of_notMem (fun h => hxy (mem_Icc.1 h).2)]
  · rw [ite_eq_right hy, ENNReal.ofReal_zero, zero_mul,
      indicator_of_notMem (fun h => hy (mem_Icc.1 h).1)]

-- The shape-2 gamma density.
private lemma gammaPDF_two_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    gammaPDF 2 r x = ENNReal.ofReal (r ^ 2 * x * Real.exp (-(r * x))) := by
  have hG : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [gammaPDF_of_nonneg hx, hG, div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two]

-- The sum of two independent exponential distances of rate `r > 0` is Erlang-2 of rate `r`.
private lemma expMeasure_conv_expMeasure {r : ℝ} (hr : 0 < r) :
    expMeasure r ∗ expMeasure r = gammaMeasure 2 r := by
  unfold expMeasure gammaMeasure
  rw [conv_withDensity_eq_lconvolution (measurable_gammaPDF 1 r) (measurable_gammaPDF 1 r)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [lconvolution, exponentialPDF_mul_exponentialPDF hr x]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
  rcases lt_or_ge x 0 with hx | hx
  · rw [Icc_eq_empty_of_lt hx, measure_empty, mul_zero, gammaPDF_of_neg hx]
  · rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
      gammaPDF_two_of_nonneg hx]
    congr 1
    ring

-- Given `t`, two independent exponential distances of rate `t / 50` add up to an Erlang-2
-- length of rate `t / 50`.
theorem map_add_prod_recombinationDistanceKernel :
    (recombinationDistanceKernel ×ₖ recombinationDistanceKernel).map
      (fun p : ℝ × ℝ => p.1 + p.2) = spanningLengthKernel := by
  ext1 t
  rw [Kernel.map_apply _ (show Measurable fun p : ℝ × ℝ => p.1 + p.2 by fun_prop),
    Kernel.prod_apply]
  rcases lt_or_ge 0 t with ht | ht
  · rw [recombinationDistanceKernel_apply_of_pos ht, spanningLengthKernel_apply_of_pos ht]
    exact expMeasure_conv_expMeasure (by positivity)
  · rw [recombinationDistanceKernel_apply_of_nonpos ht, spanningLengthKernel_apply_of_nonpos ht,
      Measure.dirac_prod_dirac, Measure.map_dirac, add_zero]

-- Given `t`, the sum of the distances to the first recombination on either side has the
-- Erlang-2 kernel.
theorem hasCondDistrib_add_of_recombinationDistance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {t D₁ D₂ : Ω → ℝ}
    (h : HasCondDistrib (fun ω => (D₁ ω, D₂ ω)) t
      (recombinationDistanceKernel ×ₖ recombinationDistanceKernel) P) :
    HasCondDistrib (fun ω => D₁ ω + D₂ ω) t spanningLengthKernel P := by
  have h' := h.comp_left (f := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop)
  rwa [map_add_prod_recombinationDistanceKernel] at h'

/-! ### Laws with a density on `l ≥ 0` -/

private lemma ite_nonneg_of_nonneg {f : ℝ → ℝ} (hf0 : ∀ l, 0 ≤ l → 0 ≤ f l) (l : ℝ) :
    0 ≤ (if 0 ≤ l then f l else 0) := by
  split_ifs with hl
  · exact hf0 l hl
  · exact le_rfl

private lemma measurable_ite {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun l : ℝ => if 0 ≤ l then f l else 0 :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) hf measurable_const

private lemma measurable_ofReal_ite {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun l : ℝ => ENNReal.ofReal (if 0 ≤ l then f l else 0) :=
  (measurable_ite hf).ennreal_ofReal

-- A density supported on `l ≥ 0` gives `[u, v]`, for `0 ≤ u ≤ v`, the integral of its formula.
private lemma withDensity_real_Icc {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ l, 0 ≤ l → 0 ≤ f l)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (volume.withDensity fun l => ENNReal.ofReal (if 0 ≤ l then f l else 0)).real (Icc u v) =
      ∫ l in u..v, f l := by
  rw [Measure.real, withDensity_apply _ measurableSet_Icc,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (ite_nonneg_of_nonneg hf0))
      (measurable_ite hf).aestronglyMeasurable,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  refine intervalIntegral.integral_congr fun l hl => ?_
  rw [uIcc_of_le huv] at hl
  exact ite_eq_left (hu.trans (mem_Icc.1 hl).1)

-- A density supported on `l ≥ 0` gives `[u, ∞)`, for `0 ≤ u`, the integral of its formula.
private lemma withDensity_real_Ici {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ l, 0 ≤ l → 0 ≤ f l)
    {u : ℝ} (hu : 0 ≤ u) :
    (volume.withDensity fun l => ENNReal.ofReal (if 0 ≤ l then f l else 0)).real (Ici u) =
      ∫ l in Ioi u, f l := by
  rw [Measure.real, withDensity_apply _ measurableSet_Ici,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (ite_nonneg_of_nonneg hf0))
      (measurable_ite hf).aestronglyMeasurable,
    integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun l hl => ite_eq_left (hu.trans (le_of_lt hl))

/-! ### The length of the segment spanning a site -/

/-- **IBD spanning segment length law.** The law of the genetic length (in cM) of the segment
shared around a site by two haploid genomes from a population of constant haploid size `N_e`: the
mixture `spanningLengthKernel ∘ₘ expMeasure N_e⁻¹` of the Erlang-2 laws of rate `t / 50` over the
time `t` (in generations) to the most recent common ancestor, which has the exponential law
`expMeasure N_e⁻¹` of rate `N_e⁻¹`. -/
def spanningLengthLaw (Ne : ℝ) : Measure ℝ :=
  spanningLengthKernel ∘ₘ expMeasure Ne⁻¹

-- Under the model, the spanning length has the law `spanningLengthLaw N_e`.
theorem hasLaw_spanningLengthLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Ne : ℝ}
    (hNe : 0 < Ne) {t L : Ω → ℝ} (ht : HasLaw t (expMeasure Ne⁻¹) P)
    (hL : HasCondDistrib L t spanningLengthKernel P) : HasLaw L (spanningLengthLaw Ne) P := by
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hNe)
  have h := (hasLaw_map (P := expMeasure Ne⁻¹ ⊗ₘ spanningLengthKernel) (X := Prod.snd)
    measurable_snd.aemeasurable).comp (ht.prodMk_of_hasCondDistrib hL)
  rwa [← Measure.snd, Measure.snd_compProd] at h

-- For the Kingman coalescent `K` of a pair run in generations at size `N_e`, the time to the
-- most recent common ancestor `N_e * T₂` satisfies the model
-- (`RecentEffectiveSizeIBD.hasLaw_mul_T_two`), so a spanning length with the Erlang-2 kernel
-- given it has the law `spanningLengthLaw N_e`.
theorem hasLaw_spanningLengthLaw_of_kingmanTimes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (K : MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanTimes P 2)
    {Ne : ℝ} (hNe : 0 < Ne) {L : Ω → ℝ}
    (hL : HasCondDistrib L (fun ω => Ne * K.T 2 ω) spanningLengthKernel P) :
    HasLaw L (spanningLengthLaw Ne) P :=
  hasLaw_spanningLengthLaw hNe (RecentEffectiveSizeIBD.hasLaw_mul_T_two K hNe) hL

-- The joint density of the time and the spanning length, integrated over the time.
private lemma lintegral_exponentialPDF_mul_gammaPDF_two {Ne : ℝ} (hNe : 0 < Ne) (l : ℝ) :
    ∫⁻ t, gammaPDF 1 Ne⁻¹ t * gammaPDF 2 (t / 50) l =
      ENNReal.ofReal (if 0 ≤ l then 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 else 0) := by
  rcases lt_or_ge l 0 with hl | hl
  · simp [gammaPDF_of_neg hl, ite_eq_right (not_le.2 hl)]
  rw [ite_eq_left hl]
  set c : ℝ := Ne⁻¹ + l / 50 with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ t, gammaPDF 1 Ne⁻¹ t * gammaPDF 2 (t / 50) l =
      ENNReal.ofReal (l / (2500 * Ne)) *
        ENNReal.ofReal (if 0 < t then t ^ ((3 : ℝ) - 1) * Real.exp (-(c * t)) else 0) := by
    intro t
    change exponentialPDF Ne⁻¹ t * _ = _
    rw [exponentialPDF_eq, gammaPDF_two_of_nonneg hl]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [ite_eq_right (not_le.2 ht), ite_eq_right (not_lt.2 ht.le)]
      simp
    · simp
    · rw [ite_eq_left ht.le, ite_eq_left ht, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
      have he : Real.exp (-(Ne⁻¹ * t)) * Real.exp (-(t / 50 * l)) = Real.exp (-(c * t)) := by
        rw [← Real.exp_add, hc]
        ring_nf
      rw [← he]
      field_simp
      ring
  simp_rw [hpt]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc0, ← ENNReal.ofReal_mul (by positivity),
    hG3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hc]
  congr 1
  field_simp
  ring

-- The spanning length law has the density `100 * N_e ^ 2 * l / (50 + l * N_e) ^ 3` on `l ≥ 0`.
theorem spanningLengthLaw_eq_withDensity {Ne : ℝ} (hNe : 0 < Ne) :
    spanningLengthLaw Ne = volume.withDensity fun l =>
      ENNReal.ofReal (if 0 ≤ l then 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 else 0) := by
  ext A hA
  rw [spanningLengthLaw, Measure.bind_apply hA (Kernel.aemeasurable _), withDensity_apply _ hA,
    expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF 1 _)
      (Kernel.measurable_coe _ hA)]
  have hae : (fun t => (gammaPDF 1 Ne⁻¹ * fun t => spanningLengthKernel t A) t) =ᵐ[volume]
      fun t => ∫⁻ l in A, gammaPDF 1 Ne⁻¹ t * gammaPDF 2 (t / 50) l := by
    filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := 0))] with t ht0
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with ht | ht
    · simp [gammaPDF_of_neg ht]
    · rw [Pi.mul_apply, spanningLengthKernel_apply_of_pos ht, gammaMeasure, withDensity_apply _ hA,
        lintegral_const_mul _ (measurable_gammaPDF 2 _)]
  rw [lintegral_congr_ae hae, lintegral_lintegral_swap
    (((measurable_gammaPDF 1 _).comp measurable_fst).mul (measurable_gammaPDF_div 2)).aemeasurable]
  exact lintegral_congr fun l => lintegral_exponentialPDF_mul_gammaPDF_two hNe l

/-! ### Interval probabilities of the spanning length -/

private lemma spanningFormula_nonneg {Ne l : ℝ} (hNe : 0 < Ne) (hl : 0 ≤ l) :
    0 ≤ 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 := by
  have : 0 < 50 + l * Ne := by nlinarith
  exact div_nonneg (mul_nonneg (by positivity) hl) (pow_nonneg this.le 3)

-- `-(100 * (25 + N_e * x) / (50 + N_e * x) ^ 2)` is an antiderivative of the spanning density.
private lemma hasDerivAt_spanningTail {Ne x : ℝ} (hx : 0 < 50 + Ne * x) :
    HasDerivAt (fun y => -(100 * (25 + Ne * y) / (50 + Ne * y) ^ 2))
      (100 * Ne ^ 2 * x / (50 + x * Ne) ^ 3) x := by
  have h1 : HasDerivAt (fun y => 100 * (25 + Ne * y)) (100 * (Ne * 1)) x :=
    (((hasDerivAt_id x).const_mul Ne).const_add 25).const_mul 100
  have h2 : HasDerivAt (fun y => (50 + Ne * y) ^ 2) (2 * (50 + Ne * x) ^ (2 - 1) * (Ne * 1)) x :=
    (((hasDerivAt_id x).const_mul Ne).const_add 50).pow 2
  convert (h1.div h2 (pow_ne_zero 2 hx.ne')).neg using 1
  have hx' : 50 + x * Ne ≠ 0 := by rw [mul_comm]; exact hx.ne'
  have hx'' := hx.ne'
  field_simp
  ring

private lemma tendsto_spanningTail {Ne : ℝ} (hNe : 0 < Ne) :
    Tendsto (fun y => -(100 * (25 + Ne * y) / (50 + Ne * y) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y => 50 + Ne * y) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hNe)
  have h2 : Tendsto (fun y => 100 / (50 + Ne * y)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun y => 100 * (25 + Ne * y) / (50 + Ne * y) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with y hy
      have : 0 ≤ Ne * y := mul_nonneg hNe.le hy
      exact div_nonneg (by linarith) (by positivity)
    · filter_upwards [eventually_ge_atTop 0] with y hy
      have : 0 ≤ Ne * y := mul_nonneg hNe.le hy
      have hpos : 0 < 50 + Ne * y := by linarith
      rw [div_le_div_iff₀ (pow_pos hpos 2) hpos]
      nlinarith
  simpa using h3.neg

-- The integral of the spanning density over `[u, v]`, for `0 ≤ u` and `0 ≤ v`.
theorem integral_spanningDensity {Ne u v : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫ l in u..v, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 =
      100 * Ne ^ 2 * (v - u) * (25 * (u + v) + u * v * Ne) /
        ((50 + u * Ne) ^ 2 * (50 + v * Ne) ^ 2) := by
  have hpos : ∀ x ∈ uIcc u v, 0 < 50 + Ne * x := fun x hx => by
    have : 0 ≤ x := by rcases mem_uIcc.1 hx with h | h <;> linarith [h.1, h.2]
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_spanningTail (hpos x hx)) (ContinuousOn.intervalIntegrable ?_)]
  · have hu' : 50 + u * Ne ≠ 0 := by nlinarith
    have hv' : 50 + v * Ne ≠ 0 := by nlinarith
    rw [mul_comm Ne u, mul_comm Ne v]
    field_simp
    ring
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero 3 ?_
    have := hpos x hx
    rw [mul_comm] at this
    exact this.ne'

-- The integral of the spanning density over `(u, ∞)`, for `0 ≤ u`.
theorem integral_Ioi_spanningDensity {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) :
    ∫ l in Ioi u, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 =
      100 * (25 + Ne * u) / (50 + Ne * u) ^ 2 := by
  have hpos : ∀ x, u ≤ x → 0 < 50 + Ne * x := fun x hx => by nlinarith
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_spanningTail (hpos u le_rfl)).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_spanningTail (hpos x (le_of_lt hx)))
    (fun x hx => spanningFormula_nonneg hNe (hu.trans (le_of_lt hx))) (tendsto_spanningTail hNe)]
  ring

theorem spanningLengthLaw_real_Icc {Ne u v : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) (huv : u ≤ v) :
    (spanningLengthLaw Ne).real (Icc u v) = ∫ l in u..v, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 := by
  rw [spanningLengthLaw_eq_withDensity hNe]
  exact withDensity_real_Icc (by fun_prop) (fun l hl => spanningFormula_nonneg hNe hl) hu huv

theorem spanningLengthLaw_real_Ici {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) :
    (spanningLengthLaw Ne).real (Ici u) = ∫ l in Ioi u, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 := by
  rw [spanningLengthLaw_eq_withDensity hNe]
  exact withDensity_real_Ici (by fun_prop) (fun l hl => spanningFormula_nonneg hNe hl) hu

theorem isProbabilityMeasure_spanningLengthLaw {Ne : ℝ} (hNe : 0 < Ne) :
    IsProbabilityMeasure (spanningLengthLaw Ne) := by
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hNe)
  unfold spanningLengthLaw
  infer_instance

/-! ### The expected fraction of sites in shared segments of a given length -/

-- For a finite nonempty set `Γ` of sites, each under the model, the expected fraction of the
-- sites whose spanning length lies in a measurable set `S` is `spanningLengthLaw N_e S`.
theorem integral_fraction_eq_spanningLengthLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ι : Type*} {Γ : Finset ι} (hΓ : Γ.Nonempty) {Ne : ℝ} (hNe : 0 < Ne)
    {t L : ι → Ω → ℝ}
    (h : ∀ γ ∈ Γ, HasLaw (t γ) (expMeasure Ne⁻¹) P ∧
      HasCondDistrib (L γ) (t γ) spanningLengthKernel P)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ ω, (Γ.card : ℝ)⁻¹ * ∑ γ ∈ Γ, S.indicator 1 (L γ ω) ∂P = (spanningLengthLaw Ne).real S := by
  obtain ⟨γ₀, hγ₀⟩ := hΓ
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hNe)
  have hP : IsProbabilityMeasure P := (h γ₀ hγ₀).1.isProbabilityMeasure
  have hL : ∀ γ ∈ Γ, HasLaw (L γ) (spanningLengthLaw Ne) P := fun γ hγ =>
    hasLaw_spanningLengthLaw hNe (h γ hγ).1 (h γ hγ).2
  have hint : ∀ γ ∈ Γ, ∫ ω, S.indicator (1 : ℝ → ℝ) (L γ ω) ∂P =
      (spanningLengthLaw Ne).real S := fun γ hγ => by
    rw [show (fun ω => S.indicator (1 : ℝ → ℝ) (L γ ω)) = S.indicator 1 ∘ L γ from rfl,
      (hL γ hγ).integral_comp ((measurable_one.indicator hS).aestronglyMeasurable),
      integral_indicator_one hS]
  have hintg : ∀ γ ∈ Γ, Integrable (fun ω => S.indicator (1 : ℝ → ℝ) (L γ ω)) P := fun γ hγ => by
    have : IsFiniteMeasure (spanningLengthLaw Ne) := (hL γ hγ).isFiniteMeasure_iff.1 inferInstance
    exact (hL γ hγ).integrable_comp ((integrable_const (1 : ℝ)).indicator hS)
  rw [integral_const_mul, integral_finsetSum _ hintg, Finset.sum_congr rfl hint, Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Finset.card_pos.2 ⟨γ₀, hγ₀⟩).ne'), one_mul]

/-! ### The length of a shared segment -/

/-- **IBD segment length law.** The law of the genetic length (in cM) of a segment shared by two
haploid genomes from a population of constant haploid size `N_e`: the spanning segment length law
`spanningLengthLaw N_e` size-biased by `l⁻¹`, that is the measure of density
`max (l⁻¹ / c) 0` with respect to it, where `c = ∫ x⁻¹ d(spanningLengthLaw N_e)(x)` and
`0⁻¹ = 0`. A site falls in a segment with probability proportional to the segment's length, and
this size-biasing removes that factor (Palamara et al. 2012, equation (10)). -/
def segmentLengthLaw (Ne : ℝ) : Measure ℝ :=
  (spanningLengthLaw Ne).withDensity fun l =>
    ENNReal.ofReal (l⁻¹ / ∫ x, x⁻¹ ∂spanningLengthLaw Ne)

private lemma segmentFormula_nonneg {Ne l : ℝ} (hNe : 0 < Ne) (hl : 0 ≤ l) :
    0 ≤ 2 * 50 ^ 2 * Ne / (50 + l * Ne) ^ 3 := by
  have : 0 < 50 + l * Ne := by nlinarith
  exact div_nonneg (by positivity) (pow_nonneg this.le 3)

-- `-(50 ^ 2 / (50 + N_e * x) ^ 2)` is an antiderivative of the segment density.
private lemma hasDerivAt_segmentTail {Ne x : ℝ} (hx : 0 < 50 + Ne * x) :
    HasDerivAt (fun y => -(50 ^ 2 * ((50 + Ne * y) ^ 2)⁻¹))
      (2 * 50 ^ 2 * Ne / (50 + x * Ne) ^ 3) x := by
  have h2 : HasDerivAt (fun y => (50 + Ne * y) ^ 2) (2 * (50 + Ne * x) ^ (2 - 1) * (Ne * 1)) x :=
    (((hasDerivAt_id x).const_mul Ne).const_add 50).pow 2
  convert ((h2.inv (pow_ne_zero 2 hx.ne')).const_mul (50 ^ 2)).neg using 1
  have hx' : 50 + x * Ne ≠ 0 := by rw [mul_comm]; exact hx.ne'
  have hx'' := hx.ne'
  field_simp
  ring

private lemma tendsto_segmentTail {Ne : ℝ} (hNe : 0 < Ne) :
    Tendsto (fun y => -(50 ^ 2 * ((50 + Ne * y) ^ 2)⁻¹)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y => 50 + Ne * y) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hNe)
  have h2 : Tendsto (fun y => ((50 + Ne * y) ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp h1).inv_tendsto_atTop
  simpa using (h2.const_mul (50 ^ 2)).neg

-- The integral of the segment density over `[u, v]`, for `0 ≤ u` and `0 ≤ v`.
theorem integral_segmentDensity {Ne u v : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫ l in u..v, 2 * 50 ^ 2 * Ne / (50 + l * Ne) ^ 3 =
      50 ^ 2 * (((50 + Ne * u) ^ 2)⁻¹ - ((50 + Ne * v) ^ 2)⁻¹) := by
  have hpos : ∀ x ∈ uIcc u v, 0 < 50 + Ne * x := fun x hx => by
    have : 0 ≤ x := by rcases mem_uIcc.1 hx with h | h <;> linarith [h.1, h.2]
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_segmentTail (hpos x hx)) (ContinuousOn.intervalIntegrable ?_)]
  · ring
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero 3 ?_
    have := hpos x hx
    rw [mul_comm] at this
    exact this.ne'

-- The integral of the segment density over `(u, ∞)`, for `0 ≤ u`.
theorem integral_Ioi_segmentDensity {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) :
    ∫ l in Ioi u, 2 * 50 ^ 2 * Ne / (50 + l * Ne) ^ 3 = 50 ^ 2 * ((50 + Ne * u) ^ 2)⁻¹ := by
  have hpos : ∀ x, u ≤ x → 0 < 50 + Ne * x := fun x hx => by nlinarith
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_segmentTail (hpos u le_rfl)).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_segmentTail (hpos x (le_of_lt hx)))
    (fun x hx => segmentFormula_nonneg hNe (hu.trans (le_of_lt hx))) (tendsto_segmentTail hNe)]
  ring

-- The normalizing constant of the size-biasing: `∫ x⁻¹ d(spanningLengthLaw N_e)(x) = N_e / 50`.
theorem integral_inv_spanningLengthLaw {Ne : ℝ} (hNe : 0 < Ne) :
    ∫ x, x⁻¹ ∂spanningLengthLaw Ne = Ne / 50 := by
  rw [spanningLengthLaw_eq_withDensity hNe, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_ite (by fun_prop)) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun x : ℝ => (ENNReal.ofReal
      (if 0 ≤ x then 100 * Ne ^ 2 * x / (50 + x * Ne) ^ 3 else 0)).toReal • x⁻¹) =
      (Ioi 0).indicator fun x => Ne / 50 * (2 * 50 ^ 2 * Ne / (50 + x * Ne) ^ 3) := by
    funext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [ite_eq_right (not_le.2 hx), indicator_of_notMem (show x ∉ Ioi 0 from not_lt.2 hx.le)]
    · simp
    · rw [indicator_of_mem (show x ∈ Ioi 0 from hx), ite_eq_left hx.le,
        ENNReal.toReal_ofReal (spanningFormula_nonneg hNe hx.le), smul_eq_mul]
      have : 50 + x * Ne ≠ 0 := by nlinarith
      have hx' := hx.ne'
      field_simp
      ring
  rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_segmentDensity hNe le_rfl]
  norm_num

-- The segment length law has the density `2 * 50 ^ 2 * N_e / (50 + l * N_e) ^ 3` on `l ≥ 0`.
theorem segmentLengthLaw_eq_withDensity {Ne : ℝ} (hNe : 0 < Ne) :
    segmentLengthLaw Ne = volume.withDensity fun l =>
      ENNReal.ofReal (if 0 ≤ l then 2 * 50 ^ 2 * Ne / (50 + l * Ne) ^ 3 else 0) := by
  rw [segmentLengthLaw, integral_inv_spanningLengthLaw hNe, spanningLengthLaw_eq_withDensity hNe,
    ← withDensity_mul _ (measurable_ofReal_ite (by fun_prop)) (by fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := 0))] with l hl0
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul
    (ite_nonneg_of_nonneg (fun l hl => spanningFormula_nonneg hNe hl) l)]
  congr 1
  rcases lt_or_gt_of_ne (show l ≠ 0 from hl0) with hl | hl
  · simp [ite_eq_right (not_le.2 hl)]
  · rw [ite_eq_left hl.le, ite_eq_left hl.le]
    have : 50 + l * Ne ≠ 0 := by nlinarith
    have hl' := hl.ne'
    have hNe' := hNe.ne'
    field_simp
    ring

theorem segmentLengthLaw_real_Icc {Ne u v : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) (huv : u ≤ v) :
    (segmentLengthLaw Ne).real (Icc u v) =
      50 ^ 2 * (((50 + Ne * u) ^ 2)⁻¹ - ((50 + Ne * v) ^ 2)⁻¹) := by
  rw [segmentLengthLaw_eq_withDensity hNe,
    withDensity_real_Icc (by fun_prop) (fun l hl => segmentFormula_nonneg hNe hl) hu huv,
    integral_segmentDensity hNe hu (hu.trans huv)]

theorem segmentLengthLaw_real_Ici {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) :
    (segmentLengthLaw Ne).real (Ici u) = 50 ^ 2 * ((50 + Ne * u) ^ 2)⁻¹ := by
  rw [segmentLengthLaw_eq_withDensity hNe,
    withDensity_real_Ici (by fun_prop) (fun l hl => segmentFormula_nonneg hNe hl) hu,
    integral_Ioi_segmentDensity hNe hu]

-- On a set of nonnegative lengths, the first moment of the segment law is `50 / N_e` times the
-- spanning law of that set.
private lemma setIntegral_id_segmentLengthLaw {Ne : ℝ} (hNe : 0 < Ne) {S : Set ℝ}
    (hS : MeasurableSet S) (hS0 : S ⊆ Ici 0) :
    ∫ l in S, l ∂segmentLengthLaw Ne =
      50 / Ne * ∫ l in S, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 := by
  rw [segmentLengthLaw_eq_withDensity hNe, restrict_withDensity hS,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_ite (by fun_prop))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun hS fun l hl => ?_
  have hl0 : 0 ≤ l := hS0 hl
  rw [ite_eq_left hl0, ENNReal.toReal_ofReal (segmentFormula_nonneg hNe hl0), smul_eq_mul]
  have : 50 + l * Ne ≠ 0 := by nlinarith
  have hNe' := hNe.ne'
  field_simp
  ring

-- The conditional mean of the segment length given `s ∈ [u, v]`, for `0 ≤ u < v`.
theorem integral_cond_segmentLengthLaw_Icc {Ne u v : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u)
    (huv : u < v) :
    ∫ l, l ∂(segmentLengthLaw Ne)[|Icc u v] =
      (50 * v + 2 * u * (25 + Ne * v)) / (100 + Ne * (u + v)) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    segmentLengthLaw_real_Icc hNe hu huv.le,
    setIntegral_id_segmentLengthLaw hNe measurableSet_Icc fun l hl => hu.trans hl.1,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv.le,
    integral_spanningDensity hNe hu (hu.trans huv.le), smul_eq_mul]
  have hu' : 0 < 50 + Ne * u := by nlinarith
  have hv' : 0 < 50 + Ne * v := by nlinarith
  have hdiff : ((50 + Ne * u) ^ 2)⁻¹ - ((50 + Ne * v) ^ 2)⁻¹ =
      Ne * (v - u) * (100 + Ne * (u + v)) / ((50 + Ne * u) ^ 2 * (50 + Ne * v) ^ 2) := by
    field_simp
    ring
  have hvu : v - u ≠ 0 := sub_ne_zero.2 huv.ne'
  have h100 : 100 + Ne * (u + v) ≠ 0 := by nlinarith
  have hNe' := hNe.ne'
  have hu'' := hu'.ne'
  have hv'' := hv'.ne'
  rw [hdiff, mul_comm u Ne, mul_comm v Ne]
  field_simp
  ring

-- The conditional mean of the segment length given `s ≥ u`, for `0 ≤ u`.
theorem integral_cond_segmentLengthLaw_Ici {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) :
    ∫ l, l ∂(segmentLengthLaw Ne)[|Ici u] = 50 / Ne + 2 * u := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    segmentLengthLaw_real_Ici hNe hu,
    setIntegral_id_segmentLengthLaw hNe measurableSet_Ici fun l hl => hu.trans hl,
    integral_Ici_eq_integral_Ioi, integral_Ioi_spanningDensity hNe hu, smul_eq_mul]
  have hu' : 50 + Ne * u ≠ 0 := by nlinarith
  have hNe' := hNe.ne'
  field_simp
  ring

-- The mean segment length is `50 / N_e`.
theorem integral_id_segmentLengthLaw {Ne : ℝ} (hNe : 0 < Ne) :
    ∫ l, l ∂segmentLengthLaw Ne = 50 / Ne := by
  rw [segmentLengthLaw_eq_withDensity hNe, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_ite (by fun_prop)) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun x : ℝ => (ENNReal.ofReal
      (if 0 ≤ x then 2 * 50 ^ 2 * Ne / (50 + x * Ne) ^ 3 else 0)).toReal • x) =
      (Ioi 0).indicator fun x => 50 / Ne * (100 * Ne ^ 2 * x / (50 + x * Ne) ^ 3) := by
    funext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [ite_eq_right (not_le.2 hx), indicator_of_notMem (show x ∉ Ioi 0 from not_lt.2 hx.le)]
    · simp
    · rw [indicator_of_mem (show x ∈ Ioi 0 from hx), ite_eq_left hx.le,
        ENNReal.toReal_ofReal (segmentFormula_nonneg hNe hx.le), smul_eq_mul]
      have : 50 + x * Ne ≠ 0 := by nlinarith
      have hNe' := hNe.ne'
      field_simp
      ring
  rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_spanningDensity hNe le_rfl]
  norm_num

-- Length-biasing the segment law gives back the spanning law.
theorem withDensity_segmentLengthLaw {Ne : ℝ} (hNe : 0 < Ne) :
    (segmentLengthLaw Ne).withDensity (fun l => ENNReal.ofReal (l / ∫ x, x ∂segmentLengthLaw Ne)) =
      spanningLengthLaw Ne := by
  rw [integral_id_segmentLengthLaw hNe, segmentLengthLaw_eq_withDensity hNe,
    ← withDensity_mul _ (measurable_ofReal_ite (by fun_prop)) (by fun_prop),
    spanningLengthLaw_eq_withDensity hNe]
  congr 1
  funext l
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul
    (ite_nonneg_of_nonneg (fun l hl => segmentFormula_nonneg hNe hl) l)]
  congr 1
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · simp [ite_eq_right (not_le.2 hl)]
  · simp
  · rw [ite_eq_left hl.le, ite_eq_left hl.le]
    have : 50 + l * Ne ≠ 0 := by nlinarith
    have hNe' := hNe.ne'
    field_simp
    ring

-- The segment law is the only probability law of positive lengths whose length-biased version
-- is the spanning law.
theorem eq_segmentLengthLaw_of_withDensity_eq {Ne : ℝ} (hNe : 0 < Ne) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Iic 0) = 0)
    (h : ν.withDensity (fun l => ENNReal.ofReal (l / ∫ x, x ∂ν)) = spanningLengthLaw Ne) :
    ν = segmentLengthLaw Ne := by
  set m := ∫ x, x ∂ν with hm
  have hpos : ∀ᵐ l ∂ν, 0 < l := by
    rw [ae_iff]
    simp only [not_lt]
    exact hν
  have hm0 : 0 < m := by
    by_contra hm0
    have h0 : ν.withDensity (fun l => ENNReal.ofReal (l / m)) = 0 := by
      rw [← withDensity_zero]
      refine withDensity_congr_ae ?_
      filter_upwards [hpos] with l hl
      exact ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos hl.le (not_lt.1 hm0))
    have := isProbabilityMeasure_spanningLengthLaw hNe
    rw [h] at h0
    exact IsProbabilityMeasure.ne_zero _ h0
  have hinv : ∫ x, x⁻¹ ∂spanningLengthLaw Ne = m⁻¹ := by
    rw [← h, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rw [integral_congr_ae (g := fun _ => m⁻¹) ?_]
    · simp
    · filter_upwards [hpos] with l hl
      rw [ENNReal.toReal_ofReal (div_nonneg hl.le hm0.le), smul_eq_mul]
      field_simp
  rw [segmentLengthLaw, hinv, ← h, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  conv_lhs => rw [← withDensity_one (μ := ν)]
  refine withDensity_congr_ae ?_
  filter_upwards [hpos] with l hl
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_nonneg hl.le hm0.le), Pi.one_apply]
  have hl' := hl.ne'
  have hm' := hm0.ne'
  rw [show l / m * (l⁻¹ / m⁻¹) = 1 by field_simp, ENNReal.ofReal_one]

/-! ### The estimator of the population size -/

/-- **IBD population size estimate.** From the observed fraction `p̂` of the genome shared through
segments longer than `u` cM, the estimate `N̂_e = 50 * (1 - p̂ + √(1 - p̂)) / (u * p̂)` of the
constant haploid population size (Palamara et al. 2012, equation (20)). Lean's conventions
`√x = 0` for `x < 0` and `x / 0 = 0` apply. -/
def populationSizeEstimate (u p : ℝ) : ℝ :=
  50 * (1 - p + √(1 - p)) / (u * p)

theorem spanningTail_pos {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) :
    0 < 100 * (25 + Ne * u) / (50 + Ne * u) ^ 2 := by
  have : 0 ≤ Ne * u := mul_nonneg hNe.le hu
  exact div_pos (by linarith) (pow_pos (by linarith) 2)

theorem spanningTail_lt_one {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 < u) :
    100 * (25 + Ne * u) / (50 + Ne * u) ^ 2 < 1 := by
  have : 0 < Ne * u := mul_pos hNe hu
  rw [div_lt_one (pow_pos (by linarith) 2)]
  nlinarith

theorem populationSizeEstimate_spanningTail {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 < u) :
    populationSizeEstimate u (100 * (25 + Ne * u) / (50 + Ne * u) ^ 2) = Ne := by
  have hx : 0 < Ne * u := mul_pos hNe hu
  have ha : 50 + Ne * u ≠ 0 := by linarith
  have hb : 25 + Ne * u ≠ 0 := by linarith
  have hu' := hu.ne'
  have h1 : 1 - 100 * (25 + Ne * u) / (50 + Ne * u) ^ 2 = (Ne * u / (50 + Ne * u)) ^ 2 := by
    field_simp
    ring
  rw [populationSizeEstimate, h1, Real.sqrt_sq (div_nonneg hx.le (by linarith))]
  field_simp
  ring

theorem populationSizeEstimate_pos {u p : ℝ} (hu : 0 < u) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < populationSizeEstimate u p := by
  have : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith)
  exact div_pos (by nlinarith) (mul_pos hu hp0)

theorem spanningTail_populationSizeEstimate {u p : ℝ} (hu : 0 < u) (hp0 : 0 < p) (hp1 : p < 1) :
    100 * (25 + populationSizeEstimate u p * u) / (50 + populationSizeEstimate u p * u) ^ 2 =
      p := by
  have hs0 : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith)
  have hs1 : √(1 - p) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hs2 : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  unfold populationSizeEstimate
  generalize √(1 - p) = s at hs0 hs1 hs2 ⊢
  obtain rfl : p = 1 - s ^ 2 := by linarith
  have h1s : 1 - s ≠ 0 := by linarith
  have h1s' : 1 + s ≠ 0 := by linarith
  have hu' := hu.ne'
  have hx : 50 * (1 - (1 - s ^ 2) + s) / (u * (1 - s ^ 2)) * u = 50 * s / (1 - s) := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
    field_simp
    ring
  have h50 : 50 + 50 * s / (1 - s) = 50 / (1 - s) := by
    field_simp
    ring
  have h25 : 25 + 50 * s / (1 - s) = 25 * (1 + s) / (1 - s) := by
    field_simp
    ring
  rw [hx, h50, h25]
  field_simp
  ring

theorem pos_lt_one_of_populationSizeEstimate_pos {u p : ℝ} (hu : 0 < u)
    (h : 0 < populationSizeEstimate u p) : 0 < p ∧ p < 1 := by
  unfold populationSizeEstimate at h
  constructor
  · by_contra hp
    have hp : p ≤ 0 := not_lt.1 hp
    have : 0 ≤ √(1 - p) := Real.sqrt_nonneg _
    exact absurd h (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by nlinarith)
      (mul_nonpos_of_nonneg_of_nonpos hu.le hp)))
  · by_contra hp
    have hp : 1 ≤ p := not_lt.1 hp
    rw [Real.sqrt_eq_zero'.2 (by linarith), add_zero] at h
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg hu.le (by linarith))))

-- Solving `p̂ = 100 * (25 + N_e * u) / (50 + N_e * u) ^ 2` for `N_e > 0`, when `u > 0`.
theorem spanningTail_eq_iff {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 < u) (p : ℝ) :
    100 * (25 + Ne * u) / (50 + Ne * u) ^ 2 = p ↔ Ne = populationSizeEstimate u p := by
  constructor
  · rintro rfl
    exact (populationSizeEstimate_spanningTail hNe hu).symm
  · intro h
    obtain ⟨hp0, hp1⟩ := pos_lt_one_of_populationSizeEstimate_pos hu (h ▸ hNe)
    rw [h]
    exact spanningTail_populationSizeEstimate hu hp0 hp1

/-! ### Main statement -/

/-- **IBD segment length distribution in a constant-size population** (Palamara, Lencz, Darvasi
and Pe'er 2012, Material and Methods, equations (3), (4), (9)–(13), (19), (20) and Appendix B).
Two haploid genomes are sampled from a population of constant haploid size `N_e > 0` (`N_e`
counts haploid genomes, `2N` for a diploid population of `N` individuals). At a site, on a
probability space `(Ω, P)`, the time `t` (in generations) to their most recent common ancestor has
the exponential law `expMeasure N_e⁻¹`, of density `N_e⁻¹ * exp (-t / N_e)` on `t ≥ 0`, and given
`t` the genetic length `L` (in cM) of the shared segment spanning the site has the Erlang-2 law of
rate `t / 50` per cM (`spanningLengthKernel`): `HasLaw t (expMeasure N_e⁻¹) P` and
`HasCondDistrib L t spanningLengthKernel P`.

* *Two exponential distances:* if, given `t`, the distances `D₁` and `D₂` from the site to the
  first recombination on either side are independent and exponential of rate `t / 50`
  (`recombinationDistanceKernel ×ₖ recombinationDistanceKernel`), then given `t`, `D₁ + D₂` has
  the Erlang-2 law of rate `t / 50`.
* *Length spanning a site:* `L` has the law `spanningLengthLaw N_e`, which has the density
  `p(l) = 100 * N_e ^ 2 * l / (50 + l * N_e) ^ 3` on `l ≥ 0`, and `0` on `l < 0`. For
  `0 ≤ u ≤ v`, `P(L ∈ [u, v]) = ∫_u^v p(l) dl`, which is
  `100 * N_e ^ 2 * (v - u) * (25 * (u + v) + u * v * N_e)` divided by
  `(50 + u * N_e) ^ 2 * (50 + v * N_e) ^ 2`; for `0 ≤ u`, `P(L ≥ u) = ∫_u^∞ p(l) dl`, which is
  `100 * (25 + N_e * u) / (50 + N_e * u) ^ 2`.
* *Expected fraction of the genome:* for a finite nonempty set `Γ` of sites, each with its own
  time `t γ` and spanning length `L γ` under the model, the expected fraction
  `|Γ|⁻¹ * ∑_{γ ∈ Γ} 1[L γ ∈ [u, v]]` of sites spanned by a shared segment with length in
  `[u, v]` equals the formula above for `P(L ∈ [u, v])` when `0 ≤ u ≤ v`, and the expected
  fraction with length in `[u, ∞)` is `100 * (25 + N_e * u) / (50 + N_e * u) ^ 2` when `0 ≤ u`.
* *Length of a segment:* the segment length law `segmentLengthLaw N_e`, the spanning law
  size-biased by `l⁻¹`, has the density `2 * 50 ^ 2 * N_e / (50 + l * N_e) ^ 3` on `l ≥ 0`, and
  `0` on `l < 0`. Its length-biased version, of density `l / ∫ x d(segmentLengthLaw N_e)(x)` with
  respect to it, is `spanningLengthLaw N_e`, and no other probability law `ν` with
  `ν (-∞, 0] = 0` has a length-biased version (of density `l / ∫ x dν(x)`) equal to
  `spanningLengthLaw N_e`. Its mean is `50 / N_e`. For `0 ≤ u ≤ v`,
  `P(s ∈ [u, v]) = 50 ^ 2 * ((50 + N_e * u) ^ (-2) - (50 + N_e * v) ^ (-2))`; for `0 ≤ u < v`,
  `E[s | s ∈ [u, v]] = (50 * v + 2 * u * (25 + N_e * v)) / (100 + N_e * (u + v))`; and for
  `0 ≤ u`, `E[s | s ≥ u] = 50 / N_e + 2 * u`.
* *Estimator:* for `u > 0`, `0 < 100 * (25 + N_e * u) / (50 + N_e * u) ^ 2 < 1`, and for every
  `p̂`, `100 * (25 + N_e * u) / (50 + N_e * u) ^ 2 = p̂` holds exactly when
  `N_e = populationSizeEstimate u p̂`, that is `50 * (1 - p̂ + √(1 - p̂)) / (u * p̂)`; for
  `0 < p̂ < 1` this estimate is positive and solves the equation in place of `N_e`. -/
theorem ibdSegmentLength_constantSize {Ne : ℝ} (hNe : 0 < Ne) :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (t D₁ D₂ : Ω → ℝ),
      HasLaw t (expMeasure Ne⁻¹) P →
      HasCondDistrib (fun ω => (D₁ ω, D₂ ω)) t
        (recombinationDistanceKernel ×ₖ recombinationDistanceKernel) P →
      HasCondDistrib (fun ω => D₁ ω + D₂ ω) t spanningLengthKernel P) ∧
    ((∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (t L : Ω → ℝ),
      HasLaw t (expMeasure Ne⁻¹) P → HasCondDistrib L t spanningLengthKernel P →
      HasLaw L (spanningLengthLaw Ne) P) ∧
    spanningLengthLaw Ne = volume.withDensity (fun l =>
      ENNReal.ofReal (if 0 ≤ l then 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 else 0)) ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v →
      (spanningLengthLaw Ne).real (Icc u v) =
          ∫ l in u..v, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 ∧
        ∫ l in u..v, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 =
          100 * Ne ^ 2 * (v - u) * (25 * (u + v) + u * v * Ne) /
            ((50 + u * Ne) ^ 2 * (50 + v * Ne) ^ 2)) ∧
    (∀ u : ℝ, 0 ≤ u →
      (spanningLengthLaw Ne).real (Ici u) =
          ∫ l in Ioi u, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 ∧
        ∫ l in Ioi u, 100 * Ne ^ 2 * l / (50 + l * Ne) ^ 3 =
          100 * (25 + Ne * u) / (50 + Ne * u) ^ 2)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type v} (Γ : Finset ι)
      (t L : ι → Ω → ℝ), Γ.Nonempty →
      (∀ γ ∈ Γ, HasLaw (t γ) (expMeasure Ne⁻¹) P ∧
        HasCondDistrib (L γ) (t γ) spanningLengthKernel P) →
      (∀ u v : ℝ, 0 ≤ u → u ≤ v →
        ∫ ω, (Γ.card : ℝ)⁻¹ * ∑ γ ∈ Γ, (Icc u v).indicator 1 (L γ ω) ∂P =
          100 * Ne ^ 2 * (v - u) * (25 * (u + v) + u * v * Ne) /
            ((50 + u * Ne) ^ 2 * (50 + v * Ne) ^ 2)) ∧
      ∀ u : ℝ, 0 ≤ u →
        ∫ ω, (Γ.card : ℝ)⁻¹ * ∑ γ ∈ Γ, (Ici u).indicator 1 (L γ ω) ∂P =
          100 * (25 + Ne * u) / (50 + Ne * u) ^ 2) ∧
    (segmentLengthLaw Ne = volume.withDensity (fun l =>
      ENNReal.ofReal (if 0 ≤ l then 2 * 50 ^ 2 * Ne / (50 + l * Ne) ^ 3 else 0)) ∧
    (segmentLengthLaw Ne).withDensity
        (fun l => ENNReal.ofReal (l / ∫ x, x ∂segmentLengthLaw Ne)) = spanningLengthLaw Ne ∧
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Iic 0) = 0 →
      ν.withDensity (fun l => ENNReal.ofReal (l / ∫ x, x ∂ν)) = spanningLengthLaw Ne →
      ν = segmentLengthLaw Ne) ∧
    ∫ l, l ∂segmentLengthLaw Ne = 50 / Ne ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v →
      (segmentLengthLaw Ne).real (Icc u v) =
        50 ^ 2 * (((50 + Ne * u) ^ 2)⁻¹ - ((50 + Ne * v) ^ 2)⁻¹)) ∧
    (∀ u v : ℝ, 0 ≤ u → u < v →
      ∫ l, l ∂(segmentLengthLaw Ne)[|Icc u v] =
        (50 * v + 2 * u * (25 + Ne * v)) / (100 + Ne * (u + v))) ∧
    ∀ u : ℝ, 0 ≤ u → ∫ l, l ∂(segmentLengthLaw Ne)[|Ici u] = 50 / Ne + 2 * u) ∧
    (∀ u : ℝ, 0 < u →
      0 < 100 * (25 + Ne * u) / (50 + Ne * u) ^ 2 ∧
        100 * (25 + Ne * u) / (50 + Ne * u) ^ 2 < 1) ∧
    (∀ u p : ℝ, 0 < u →
      (100 * (25 + Ne * u) / (50 + Ne * u) ^ 2 = p ↔ Ne = populationSizeEstimate u p)) ∧
    ∀ u p : ℝ, 0 < u → 0 < p → p < 1 →
      0 < populationSizeEstimate u p ∧
        100 * (25 + populationSizeEstimate u p * u) /
          (50 + populationSizeEstimate u p * u) ^ 2 = p := by
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hNe)
  refine ⟨@fun Ω _ P t D₁ D₂ ht hD => ?_,
    ⟨@fun Ω _ P t L ht hL => hasLaw_spanningLengthLaw hNe ht hL,
      spanningLengthLaw_eq_withDensity hNe,
      fun u v hu huv => ⟨spanningLengthLaw_real_Icc hNe hu huv,
        integral_spanningDensity hNe hu (hu.trans huv)⟩,
      fun u hu => ⟨spanningLengthLaw_real_Ici hNe hu, integral_Ioi_spanningDensity hNe hu⟩⟩,
    @fun Ω _ P ι Γ t L hΓ h => ⟨fun u v hu huv => ?_, fun u hu => ?_⟩,
    ⟨segmentLengthLaw_eq_withDensity hNe, withDensity_segmentLengthLaw hNe,
      fun ν _ hν h => eq_segmentLengthLaw_of_withDensity_eq hNe hν h,
      integral_id_segmentLengthLaw hNe,
      fun u v hu huv => segmentLengthLaw_real_Icc hNe hu huv,
      fun u v hu huv => integral_cond_segmentLengthLaw_Icc hNe hu huv,
      fun u hu => integral_cond_segmentLengthLaw_Ici hNe hu⟩,
    fun u hu => ⟨spanningTail_pos hNe hu.le, spanningTail_lt_one hNe hu⟩,
    fun u p hu => spanningTail_eq_iff hNe hu p,
    fun u p hu hp0 hp1 => ⟨populationSizeEstimate_pos hu hp0 hp1,
      spanningTail_populationSizeEstimate hu hp0 hp1⟩⟩
  · have := ht.isProbabilityMeasure
    exact hasCondDistrib_add_of_recombinationDistance hD
  · rw [integral_fraction_eq_spanningLengthLaw hΓ hNe h measurableSet_Icc,
      spanningLengthLaw_real_Icc hNe hu huv, integral_spanningDensity hNe hu (hu.trans huv)]
  · rw [integral_fraction_eq_spanningLengthLaw hΓ hNe h measurableSet_Ici,
      spanningLengthLaw_real_Ici hNe hu, integral_Ioi_spanningDensity hNe hu]

end Domains.Biology.PopulationGenetics.Coalescent.IBDSegmentLength
