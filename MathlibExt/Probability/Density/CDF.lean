/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distribution function of a law with a density

Let `f : ℝ → ℝ` be a probability density: nonnegative, integrable, with integral `1`. The law with
density `f` has distribution function `F(y) = ∫_{(-∞, y]} f`, and `F` is differentiable with
derivative `f(x)` at every point `x` where `f` is continuous. Conversely, a probability measure
on `ℝ` whose distribution function is continuous and differentiable outside a countable set has
the derivative of its distribution function as a density; this covers a distribution function
that is continuous everywhere and differentiable except at finitely many points.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_withDensity_ofReal`: the law with a probability density,
  with respect to any measure, is a probability measure.
* `ProbabilityTheory.cdf_withDensity_ofReal_eq_integral`: `F(y) = ∫_{(-∞, y]} f`.
* `ProbabilityTheory.hasDerivAt_cdf_withDensity_ofReal`: `F' = f` at continuity points of `f`.
* `ProbabilityTheory.eq_withDensity_deriv_cdf`: a distribution function that is continuous and
  differentiable outside a countable set is the integral of its derivative.

The converse uses the fundamental theorem of calculus with a countable exceptional set
(`integral_eq_of_hasDerivAt_off_countable`) and the integrability of the derivative of a monotone
function (`MonotoneOn.intervalIntegrable_deriv`).

## References

* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités I, "Fonction de répartition d'une
  variable aléatoire à densité", <https://github.com/boisgera/CDIS> at commit `afa15a2`. The
  course's titles are licensed under CC BY-NC-SA 4.0.

The results are adapted from `CDIS.cdf_withDensity_eq`, `CDIS.hasDerivAt_cdf_withDensity` and
`CDIS.eq_withDensity_deriv_cdf` in the archived
`Atlas/CDISProbability/Code/ChapterI/DensityCDF.lean` at revision `58bec24aac8a` (see
`docs/provenance/cdis-probability-migration.md`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

/-- **The law with a probability density is a probability measure.** Let $\mu$ be a measure on
$\alpha$ and let $f : \alpha \to \mathbb{R}$ be nonnegative and $\mu$-integrable with
$\int f \, d\mu = 1$. Then the measure with density $f$ with respect to $\mu$ is a probability
measure. -/
theorem isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0), hf1, ENNReal.ofReal_one]

variable {f : ℝ → ℝ}

/-- **Distribution function of a law with a density.** Let $f : \mathbb{R} \to \mathbb{R}$ be
nonnegative and integrable with $\int f = 1$, and let $F$ be the cumulative distribution function
of the probability measure with density $f$ with respect to Lebesgue measure. Then
$F(y) = \int_{(-\infty, y]} f$ for every real $y$. -/
theorem cdf_withDensity_ofReal_eq_integral (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hf1 : ∫ x, f x = 1) (y : ℝ) :
    cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) y = ∫ t in Iic y, f t := by
  have := isProbabilityMeasure_withDensity_ofReal hf0 hfi hf1
  rw [cdf_eq_real, Measure.real, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (Eventually.of_forall hf0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ hf0 t)]

/-- **The derivative of the distribution function is the density.** Let
$f : \mathbb{R} \to \mathbb{R}$ be nonnegative and integrable with $\int f = 1$, and let $F$ be the
cumulative distribution function of the probability measure with density $f$ with respect to
Lebesgue measure. If $f$ is continuous at $x$, then $F$ is differentiable at $x$ with
$F'(x) = f(x)$. -/
theorem hasDerivAt_cdf_withDensity_ofReal (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hf1 : ∫ x, f x = 1) {x : ℝ} (hc : ContinuousAt f x) :
    HasDerivAt (cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) (f x) x := by
  have key : (cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) : ℝ → ℝ) =
      fun y ↦ (∫ t in Iic (x - 1), f t) + ∫ t in (x - 1)..y, f t := by
    funext y
    rw [cdf_withDensity_ofReal_eq_integral hf0 hfi hf1,
      ← intervalIntegral.integral_Iic_sub_Iic hfi.integrableOn hfi.integrableOn]
    ring
  rw [key]
  exact (intervalIntegral.integral_hasDerivAt_right hfi.intervalIntegrable
    hfi.aestronglyMeasurable.stronglyMeasurableAtFilter hc).const_add _

/-- **A distribution function differentiable outside a countable set gives a density.** Let $\mu$
be a probability measure on $\mathbb{R}$ whose cumulative distribution function $F$ is continuous
and differentiable at every point outside a countable set $s$. Then $\mu$ is the measure with
density $F'$ with respect to Lebesgue measure, where $F'$ is `deriv F` (which is nonnegative,
since $F$ is nondecreasing). -/
theorem eq_withDensity_deriv_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {s : Set ℝ} (hs : s.Countable)
    (hd : ∀ x ∉ s, DifferentiableAt ℝ (cdf μ) x) :
    μ = volume.withDensity fun x ↦ ENNReal.ofReal (deriv (cdf μ) x) := by
  have hmono := monotone_cdf μ
  have hFTC : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, deriv (cdf μ) t = cdf μ b - cdf μ a :=
    fun a b _ ↦ integral_eq_of_hasDerivAt_off_countable _ _ hs hcont.continuousOn
      (fun x hx ↦ (hd x hx.2).hasDerivAt) (hmono.monotoneOn _).intervalIntegrable_deriv
  refine Measure.ext_of_Ioc' μ _ (fun _ _ _ ↦ measure_ne_top μ _) fun a b hab ↦ ?_
  have hint : IntegrableOn (deriv (cdf μ)) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1
      (hmono.monotoneOn _).intervalIntegrable_deriv
  conv_lhs => rw [← measure_cdf μ]
  rw [StieltjesFunction.measure_Ioc, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t ↦ hmono.deriv_nonneg),
    ← intervalIntegral.integral_of_le hab.le, hFTC a b hab.le]

end ProbabilityTheory
