/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import Domains.Biology.CancerGenomics.PassengerMutationFraction
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.WithDensity
public import MathlibExt.Probability.Median
public import MathlibExt.Probability.Process.PoissonProcessInterarrival
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaGeneratingFunction

/-!
# Fixation probability of the `k`-th surviving passenger mutation

A tumour grows from one cell as a multi-type linear birth–death process: every cell divides at
rate `b` and dies at rate `d`, with `0 < d < b` and `δ = d / b`, and at each division one daughter
cell receives a new neutral passenger mutation with probability `u`, every mutation being new
(infinitely many alleles). The passengers whose lineages survive are labelled `1, 2, …` in order
of appearance. Bozic, Gerold and Nowak approximate the population sizes at which they arise by a
Poisson process of rate `u` on `[0, M]`, `M` being the final population size, which they take
large: their integrals run over `[0, ∞)`. In this approximation the `k`-th surviving passenger
arises beside a number `z` of other cells that has the gamma law of shape `k` and rate `u`, of
density `u (z u) ^ (k - 1) e^(-z u) / (k - 1)!` (`IsPoissonProcess.hasLaw_hittingTime`,
`ProbabilityTheory.gammaPDFReal_natCast`). Given `z`, its eventual cell fraction has the law
`PassengerMutationFraction.fractionLaw z δ` of the large-time model: an atom `δ ^ z` at one, the
probability that the lineages of the `z` other cells all die out, and the distribution function
`1 - (1 - α (1 - δ)) ^ z` on `[0, 1)`. The source applies these formulas at real `z`.

This file takes that approximation as a definition and proves its consequences exactly.

* `fractionKernel δ` sends a real `z` to the measure with an atom `δ ^ z` at one and density
  `z (1 - δ) (1 - x (1 - δ)) ^ (z - 1)` on `(0, 1]`; at natural `z` it is `fractionLaw z δ`
  (`fractionKernel_natCast`).
* `kthFractionLaw k u δ` mixes `fractionKernel δ z` over the gamma law of shape `k` and rate `u`:
  the law of the eventual fraction `x_k` of the `k`-th surviving passenger in the approximation.

## Main results

* `fixation_kth_surviving_passenger`: the fixation probability is
  `ρ_k = P(x_k = 1) = ∫₀^∞ u (z u) ^ (k - 1) e^(-z u) / (k - 1)! δ ^ z dz = (u / (u - log δ)) ^ k`
  (Eqs. (1), (18) and (19)); for `0 ≤ α < 1`,
  `P(x_k ≤ α) = 1 - (1 - log (1 - (1 - δ) α) / u) ^ (-k)` (Eqs. (2), (20) and (21));
  `P(x_k ≤ α) → 1 - ρ_k` as `α → 1⁻`; the unique median of `x_k` is
  `min (1, (1 - e^(u (1 - 2 ^ (1 / k)))) / (1 - δ))` (Eq. (22)); and in the cell tree of the
  birth–death process, the fixation of a passenger implies the fixation of each passenger that
  arose earlier and whose lineage survives.

## References

* I. Bozic, J. M. Gerold, M. A. Nowak, *Quantifying clonal and subclonal passenger mutations in
  cancer evolution*, PLoS Comput. Biol. 12 (2016), e1004731, Results Eqs. (1)–(2) and Methods
  Eqs. (18)–(22). <https://doi.org/10.1371/journal.pcbi.1004731>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.SurvivingPassengerFixation

open PassengerMutationFraction BirthDeathTumourTree

/-- **Eventual fraction of a passenger beside a real number of other cells.** For real `δ`, the
kernel sends a real `z` to the measure on `ℝ` that adds a point mass of weight `max (δ ^ z, 0)` at
one to Lebesgue measure on `(0, 1]` weighted by `max (z (1 - δ) (1 - x (1 - δ)) ^ (z - 1), 0)`,
with real powers. At natural `z` it is `fractionLaw z δ` (`fractionKernel_natCast`), which for
`0 ≤ δ < 1` and `z ≥ 1` is the law of the eventual fraction of a surviving passenger that arose
beside `z` other cells in the large-time model of a linear birth–death process with
`δ = d / b` (`PassengerMutationFraction.eventual_passenger_fraction`). For `0 < δ ≤ 1` and real
`z ≥ 0` it is a probability measure (`fractionKernel_univ`) with atom `δ ^ z` at one
(`fractionKernel_singleton_one`) and distribution function `1 - (1 - α (1 - δ)) ^ z` on
`0 ≤ α < 1` (`fractionKernel_Iic`). -/
noncomputable def fractionKernel (δ : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ (volume.restrict (Ioc (0 : ℝ) 1)))
      (fun z x ↦ ENNReal.ofReal (z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1))) +
    Kernel.withDensity (Kernel.const ℝ (Measure.dirac (1 : ℝ)))
      (fun z _ ↦ ENNReal.ofReal (δ ^ z))

/-- **Law of the eventual fraction of the `k`-th surviving passenger** in Bozic, Gerold and
Nowak's approximation. For a natural `k` and real `u, δ`, the mixture of the measures
`fractionKernel δ z` over `z` distributed by the gamma law of shape `k` and rate `u`. In that
approximation the population size `z` at which the `k`-th surviving passenger arises, taken as
the number of other cells beside it, is the `k`-th point of a Poisson process of rate `u` on
`[0, ∞)` (the source's `[0, M]` with `M` large), which for `k ≥ 1` and `u > 0` has this gamma
law (`IsPoissonProcess.hasLaw_hittingTime`), and given `z` the passenger's eventual fraction has
the law `fractionKernel δ z`. For `k ≥ 1`, `u > 0` and `0 < δ ≤ 1` it is a probability measure
(`isProbabilityMeasure_kthFractionLaw`). -/
noncomputable def kthFractionLaw (k : ℕ) (u δ : ℝ) : Measure ℝ :=
  fractionKernel δ ∘ₘ gammaMeasure k u

/-! ### The eventual fraction beside a real number of other cells -/

private lemma measurable_density_uncurry (δ : ℝ) :
    Measurable (Function.uncurry fun z x : ℝ ↦
      ENNReal.ofReal (z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1))) := by
  change Measurable fun p : ℝ × ℝ ↦
    ENNReal.ofReal (p.1 * (1 - δ) * (1 - p.2 * (1 - δ)) ^ (p.1 - 1))
  fun_prop

private lemma measurable_atom_uncurry (δ : ℝ) :
    Measurable (Function.uncurry fun (z : ℝ) (_ : ℝ) ↦ ENNReal.ofReal (δ ^ z)) := by
  change Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (δ ^ p.1)
  fun_prop

-- The measure `fractionKernel δ z`, written out.
theorem fractionKernel_apply (δ z : ℝ) :
    fractionKernel δ z = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1))) +
      ENNReal.ofReal (δ ^ z) • Measure.dirac 1 := by
  rw [fractionKernel, add_apply, Kernel.withDensity_apply _ (measurable_density_uncurry δ),
    Kernel.withDensity_apply _ (measurable_atom_uncurry δ), Kernel.const_apply,
    Kernel.const_apply, withDensity_const]

-- At natural `z` the kernel is the law `fractionLaw z δ` of the eventual fraction.
theorem fractionKernel_natCast (δ : ℝ) (n : ℕ) : fractionKernel δ n = fractionLaw n δ := by
  rw [fractionKernel_apply, fractionLaw, continuousPart, survivorWeight_zero, Real.rpow_natCast]
  congr 3
  funext x
  rcases n with _ | m
  · simp [density]
  · rw [density, Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast, Nat.add_sub_cancel]

-- The atom at one is `δ ^ z`.
theorem fractionKernel_singleton_one (δ z : ℝ) :
    fractionKernel δ z {1} = ENNReal.ofReal (δ ^ z) := by
  have h0 : (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1))) {1} = 0 :=
    withDensity_absolutelyContinuous _ _ (by simp)
  simp [fractionKernel_apply, h0]

-- There is no other atom.
private lemma fractionKernel_singleton_of_ne (δ z : ℝ) {m : ℝ} (hm : m ≠ 1) :
    fractionKernel δ z {m} = 0 := by
  have h0 : (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1))) {m} = 0 :=
    withDensity_absolutelyContinuous _ _ (by simp)
  simp [fractionKernel_apply, h0, Measure.dirac_apply' _ (measurableSet_singleton m),
    Ne.symm hm]

-- No mass above one.
private lemma fractionKernel_Ioi_one (δ z : ℝ) : fractionKernel δ z (Ioi 1) = 0 := by
  rw [fractionKernel_apply, add_apply, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioi]
  simp [inter_comm (Ioi (1 : ℝ)), Ioc_inter_Ioi]

-- The base `1 - x (1 - δ)` stays positive on `[0, α]` when it is positive at `α`.
private lemma base_pos {δ α x : ℝ} (hδ : δ ≤ 1) (hpos : 0 < 1 - α * (1 - δ)) (hx : x ≤ α) :
    0 < 1 - x * (1 - δ) := by
  have := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hδ)
  linarith

private lemma continuousOn_density {z δ α : ℝ} (hδ : δ ≤ 1) (hpos : 0 < 1 - α * (1 - δ)) :
    ContinuousOn (fun x ↦ z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1)) (Icc 0 α) :=
  continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop)
    fun x hx ↦ Or.inl (base_pos hδ hpos hx.2).ne')

-- Where the base stays positive, the density integrates to the distribution function:
-- `∫₀^α z (1 - δ) (1 - x (1 - δ)) ^ (z - 1) dx = 1 - (1 - α (1 - δ)) ^ z`.
private lemma integral_density_rpow {z δ α : ℝ} (hδ : δ ≤ 1) (hα : 0 ≤ α)
    (hpos : 0 < 1 - α * (1 - δ)) :
    ∫ x in (0 : ℝ)..α, z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1) =
      1 - (1 - α * (1 - δ)) ^ z := by
  have hderiv : ∀ x ∈ uIcc 0 α, HasDerivAt (fun t ↦ 1 - (1 - t * (1 - δ)) ^ z)
      (z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1)) x := by
    intro x hx
    rw [uIcc_of_le hα] at hx
    have h1 : HasDerivAt (fun t ↦ 1 - t * (1 - δ)) (-(1 - δ)) x := by
      simpa using ((hasDerivAt_id x).mul_const (1 - δ)).const_sub 1
    convert (h1.rpow_const (Or.inl (base_pos hδ hpos hx.2).ne')).const_sub 1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_density hδ hpos).intervalIntegrable_of_Icc hα)]
  simp

private lemma lintegral_density_rpow {z δ α : ℝ} (hz : 0 ≤ z) (hδ : δ ≤ 1) (hα : 0 ≤ α)
    (hpos : 0 < 1 - α * (1 - δ)) :
    ∫⁻ x in Ioc 0 α, ENNReal.ofReal (z * (1 - δ) * (1 - x * (1 - δ)) ^ (z - 1)) =
      ENNReal.ofReal (1 - (1 - α * (1 - δ)) ^ z) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (((continuousOn_density hδ hpos).integrableOn_Icc).mono_set Ioc_subset_Icc_self),
    ← intervalIntegral.integral_of_le hα, integral_density_rpow hδ hα hpos]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hδ))
    (Real.rpow_nonneg (base_pos hδ hpos hx.2).le _)

-- For `z ≥ 0`, `0 ≤ δ ≤ 1` and `0 ≤ α < 1`, `P(x ≤ α) = 1 - (1 - α (1 - δ)) ^ z`.
theorem fractionKernel_Iic {δ z α : ℝ} (hz : 0 ≤ z) (hδ : δ ∈ Icc 0 1) (hα : α ∈ Ico 0 1) :
    fractionKernel δ z (Iic α) = ENNReal.ofReal (1 - (1 - α * (1 - δ)) ^ z) := by
  have hpos : 0 < 1 - α * (1 - δ) := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
  rw [fractionKernel_apply, add_apply, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hα.2.le,
    lintegral_density_rpow hz hδ.2 hα.1 hpos, smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic,
    indicator_of_notMem (show (1 : ℝ) ∉ Iic α from not_le.mpr hα.2)]
  simp

-- For `z ≥ 0` and `0 < δ ≤ 1` the kernel gives a probability measure.
theorem fractionKernel_univ {δ z : ℝ} (hz : 0 ≤ z) (hδ : δ ∈ Ioc 0 1) :
    fractionKernel δ z univ = 1 := by
  have hpos : 0 < 1 - 1 * (1 - δ) := by linarith [hδ.1]
  have hle : δ ^ z ≤ 1 := Real.rpow_le_one hδ.1.le hδ.2 hz
  rw [fractionKernel_apply, add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_density_rpow hz hδ.2 zero_le_one hpos, smul_apply,
    measure_univ, smul_eq_mul, mul_one, one_mul, sub_sub_cancel,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hle) (Real.rpow_nonneg hδ.1.le z), sub_add_cancel,
    ENNReal.ofReal_one]

-- The same, as an `IsProbabilityMeasure` statement.
theorem isProbabilityMeasure_fractionKernel {δ z : ℝ} (hz : 0 ≤ z) (hδ : δ ∈ Ioc 0 1) :
    IsProbabilityMeasure (fractionKernel δ z) :=
  ⟨fractionKernel_univ hz hδ⟩

/-! ### The law of the eventual fraction of the `k`-th surviving passenger -/

private lemma kthFractionLaw_apply (k : ℕ) (u δ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    kthFractionLaw k u δ s = ∫⁻ z, fractionKernel δ z s ∂gammaMeasure k u :=
  Measure.bind_apply hs (fractionKernel δ).measurable.aemeasurable

private lemma gamma_shape_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < k := by exact_mod_cast hk

-- `kthFractionLaw k u δ` is a probability measure.
theorem isProbabilityMeasure_kthFractionLaw {k : ℕ} (hk : 1 ≤ k) {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Ioc 0 1) : IsProbabilityMeasure (kthFractionLaw k u δ) := by
  have := isProbabilityMeasure_gammaMeasure (gamma_shape_pos hk) hu
  constructor
  rw [kthFractionLaw_apply k u δ MeasurableSet.univ,
    lintegral_congr_ae (g := fun _ ↦ 1) (by
      filter_upwards [ae_nonneg_gammaMeasure k u] with z hz using fractionKernel_univ hz hδ)]
  simp

-- The fixation probability `P(x_k = 1)` is the gamma average of `δ ^ z`.
theorem kthFractionLaw_real_singleton_one {k : ℕ} (hk : 1 ≤ k) {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Ioc 0 1) :
    (kthFractionLaw k u δ).real {1} = ∫ z, δ ^ z ∂gammaMeasure k u := by
  have hlog : Real.log δ < u := (Real.log_nonpos hδ.1.le hδ.2).trans_lt hu
  have hnn : ∀ z : ℝ, 0 ≤ δ ^ z := fun z ↦ Real.rpow_nonneg hδ.1.le z
  rw [measureReal_def, kthFractionLaw_apply k u δ (measurableSet_singleton 1)]
  simp_rw [fractionKernel_singleton_one]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_const_rpow_gammaMeasure (gamma_shape_pos hk) hu hδ.1 hlog) (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

-- The distribution function of `x_k` on `[0, 1)` is the gamma average of
-- `1 - (1 - α (1 - δ)) ^ z`.
theorem kthFractionLaw_real_Iic {k : ℕ} (hk : 1 ≤ k) {u δ α : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Ioc 0 1) (hα : α ∈ Ico 0 1) :
    (kthFractionLaw k u δ).real (Iic α) =
      ∫ z, (1 - (1 - α * (1 - δ)) ^ z) ∂gammaMeasure k u := by
  have := isProbabilityMeasure_gammaMeasure (gamma_shape_pos hk) hu
  have hq0 : 0 < 1 - α * (1 - δ) := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
  have hq1 : 1 - α * (1 - δ) ≤ 1 := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
  have hlog : Real.log (1 - α * (1 - δ)) < u := (Real.log_nonpos hq0.le hq1).trans_lt hu
  have hnn : 0 ≤ᵐ[gammaMeasure k u] fun z ↦ 1 - (1 - α * (1 - δ)) ^ z := by
    filter_upwards [ae_nonneg_gammaMeasure k u] with z hz
    exact sub_nonneg.mpr (Real.rpow_le_one hq0.le hq1 hz)
  have hint : Integrable (fun z ↦ 1 - (1 - α * (1 - δ)) ^ z) (gammaMeasure k u) :=
    (integrable_const 1).sub (integrable_const_rpow_gammaMeasure (gamma_shape_pos hk) hu hq0 hlog)
  rw [measureReal_def, kthFractionLaw_apply k u δ measurableSet_Iic,
    lintegral_congr_ae (g := fun z ↦ ENNReal.ofReal (1 - (1 - α * (1 - δ)) ^ z)) (by
      filter_upwards [ae_nonneg_gammaMeasure k u] with z hz using
        fractionKernel_Iic hz ⟨hδ.1.le, hδ.2⟩ hα),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

-- `(u / (u - L)) ^ k = (1 - L / u) ^ (-k)`.
private lemma div_sub_pow_eq_zpow {u L : ℝ} (hu : 0 < u) (hL : L < u) (k : ℕ) :
    (u / (u - L)) ^ k = (1 - L / u) ^ (-(k : ℤ)) := by
  have h : 1 - L / u = (u - L) / u := by field_simp
  rw [zpow_neg, zpow_natCast, h, ← inv_pow, inv_div]

-- The gamma average of `q ^ z` for `0 < q ≤ 1`.
private lemma integral_rpow_gamma {k : ℕ} (hk : 1 ≤ k) {u q : ℝ} (hu : 0 < u) (hq : q ∈ Ioc 0 1) :
    ∫ z, q ^ z ∂gammaMeasure k u = (u / (u - Real.log q)) ^ k := by
  rw [integral_const_rpow_gammaMeasure (gamma_shape_pos hk) hu hq.1
    ((Real.log_nonpos hq.1.le hq.2).trans_lt hu), Real.rpow_natCast]

-- The fixation probability in closed form: `P(x_k = 1) = (u / (u - log δ)) ^ k`.
theorem kthFractionLaw_real_singleton_one_eq {k : ℕ} (hk : 1 ≤ k) {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Ioc 0 1) : (kthFractionLaw k u δ).real {1} = (u / (u - Real.log δ)) ^ k := by
  rw [kthFractionLaw_real_singleton_one hk hu hδ, integral_rpow_gamma hk hu hδ]

-- The distribution function on `[0, 1)` in closed form:
-- `P(x_k ≤ α) = 1 - (u / (u - log (1 - α (1 - δ)))) ^ k`.
theorem kthFractionLaw_real_Iic_eq {k : ℕ} (hk : 1 ≤ k) {u δ α : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Ioc 0 1) (hα : α ∈ Ico 0 1) :
    (kthFractionLaw k u δ).real (Iic α) = 1 - (u / (u - Real.log (1 - α * (1 - δ)))) ^ k := by
  have := isProbabilityMeasure_gammaMeasure (gamma_shape_pos hk) hu
  have hq0 : 0 < 1 - α * (1 - δ) := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
  have hq1 : 1 - α * (1 - δ) ≤ 1 := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
  have hlog : Real.log (1 - α * (1 - δ)) < u := (Real.log_nonpos hq0.le hq1).trans_lt hu
  rw [kthFractionLaw_real_Iic hk hu hδ hα, integral_sub (integrable_const 1)
      (integrable_const_rpow_gammaMeasure (gamma_shape_pos hk) hu hq0 hlog),
    integral_rpow_gamma hk hu ⟨hq0, hq1⟩]
  simp

-- As `α → 1⁻`, `P(x_k ≤ α) → 1 - P(x_k = 1)`.
theorem tendsto_kthFractionLaw_real_Iic {k : ℕ} (hk : 1 ≤ k) {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Ioc 0 1) :
    Tendsto (fun α ↦ (kthFractionLaw k u δ).real (Iic α)) (𝓝[<] 1)
      (𝓝 (1 - (kthFractionLaw k u δ).real {1})) := by
  have hlog : Real.log δ < u := (Real.log_nonpos hδ.1.le hδ.2).trans_lt hu
  rw [kthFractionLaw_real_singleton_one_eq hk hu hδ]
  have heq : (fun α ↦ 1 - (u / (u - Real.log (1 - α * (1 - δ)))) ^ k) =ᶠ[𝓝[<] 1]
      fun α ↦ (kthFractionLaw k u δ).real (Iic α) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα using
      (kthFractionLaw_real_Iic_eq hk hu hδ ⟨hα.1.le, hα.2⟩).symm
  refine Tendsto.congr' heq ?_
  have h1 : (1 : ℝ) - 1 * (1 - δ) ≠ 0 := by rw [one_mul, sub_sub_cancel]; exact hδ.1.ne'
  have h2 : u - Real.log (1 - 1 * (1 - δ)) ≠ 0 := by
    rw [one_mul, sub_sub_cancel]; exact (sub_pos.mpr hlog).ne'
  have hc : ContinuousAt (fun α : ℝ ↦ 1 - (u / (u - Real.log (1 - α * (1 - δ)))) ^ k) 1 :=
    continuousAt_const.sub ((continuousAt_const.div (continuousAt_const.sub
      ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).log h1)) h2).pow k)
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

-- `H q = (u / (u - log q)) ^ k` is strictly increasing on `(0, 1]`.
private lemma strictMonoOn_pow_div_sub_log {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (fun q : ℝ ↦ (u / (u - Real.log q)) ^ k) (Ioc 0 1) := by
  intro p hp q hq hpq
  have hlogp := Real.log_nonpos hp.1.le hp.2
  have hlogq := Real.log_nonpos hq.1.le hq.2
  have hlt : Real.log p < Real.log q := Real.log_lt_log hp.1 hpq
  have h2 : u / (u - Real.log p) < u / (u - Real.log q) :=
    div_lt_div_of_pos_left hu (by linarith) (by linarith)
  exact pow_lt_pow_left₀ h2 (div_pos hu (by linarith)).le (by omega)

-- The threshold `q* = exp (u (1 - 2 ^ (1 / k)))` lies in `(0, 1)` and `H q* = 1 / 2`.
private lemma median_threshold {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    Real.exp (u * (1 - 2 ^ (1 / (k : ℝ)))) ∈ Ioo 0 1 ∧
      (u / (u - Real.log (Real.exp (u * (1 - 2 ^ (1 / (k : ℝ))))))) ^ k = 1 / 2 := by
  have hk0 := gamma_shape_pos hk
  have h2 : (1 : ℝ) < 2 ^ (1 / (k : ℝ)) := Real.one_lt_rpow (by norm_num) (by positivity)
  refine ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hu (by linarith))⟩, ?_⟩
  rw [Real.log_exp, show u - u * (1 - 2 ^ (1 / (k : ℝ))) = u * 2 ^ (1 / (k : ℝ)) by ring,
    div_mul_cancel_left₀ hu.ne', one_div (k : ℝ), inv_pow,
    Real.rpow_inv_natCast_pow (by norm_num) (by omega)]
  norm_num

-- `P(x_k ≤ α) ≤ 1 / 2` exactly below the threshold `α* = (1 - q*) / (1 - δ)`, for `0 ≤ α < 1`.
private lemma kthFractionLaw_real_Iic_le_half_iff {k : ℕ} (hk : 1 ≤ k) {u δ α : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Ioo 0 1) (hα : α ∈ Ico 0 1) :
    ((kthFractionLaw k u δ).real (Iic α) ≤ 1 / 2 ↔
        α ≤ (1 - Real.exp (u * (1 - 2 ^ (1 / (k : ℝ))))) / (1 - δ)) ∧
      ((kthFractionLaw k u δ).real (Iic α) < 1 / 2 ↔
        α < (1 - Real.exp (u * (1 - 2 ^ (1 / (k : ℝ))))) / (1 - δ)) := by
  obtain ⟨hqs, hH⟩ := median_threshold hk hu
  have hq0 : 0 < 1 - α * (1 - δ) := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
  have hq1 : 1 - α * (1 - δ) ≤ 1 := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
  have hmono := strictMonoOn_pow_div_sub_log hk hu
  have hle := hmono.le_iff_le ⟨hqs.1, hqs.2.le⟩ ⟨hq0, hq1⟩
  have hlt := hmono.lt_iff_lt ⟨hqs.1, hqs.2.le⟩ ⟨hq0, hq1⟩
  simp only [hH] at hle hlt
  rw [kthFractionLaw_real_Iic_eq hk hu ⟨hδ.1, hδ.2.le⟩ hα, le_div_iff₀ (sub_pos.mpr hδ.2),
    lt_div_iff₀ (sub_pos.mpr hδ.2)]
  constructor
  · constructor
    · intro h; have := hle.mp (by linarith); linarith
    · intro h; have := hle.mpr (by linarith); linarith
  · constructor
    · intro h; have := hlt.mp (by linarith); linarith
    · intro h; have := hlt.mpr (by linarith); linarith

-- `P(x_k = 1) ≥ 1 / 2` exactly when the threshold `α*` is at least one.
private lemma half_le_kthFractionLaw_real_singleton_one_iff {k : ℕ} (hk : 1 ≤ k) {u δ : ℝ}
    (hu : 0 < u) (hδ : δ ∈ Ioo 0 1) :
    1 / 2 ≤ (kthFractionLaw k u δ).real {1} ↔
      1 ≤ (1 - Real.exp (u * (1 - 2 ^ (1 / (k : ℝ))))) / (1 - δ) := by
  obtain ⟨hqs, hH⟩ := median_threshold hk hu
  have hle := (strictMonoOn_pow_div_sub_log hk hu).le_iff_le ⟨hqs.1, hqs.2.le⟩
    ⟨hδ.1, hδ.2.le⟩
  rw [hH] at hle
  rw [kthFractionLaw_real_singleton_one_eq hk hu ⟨hδ.1, hδ.2.le⟩, hle,
    one_le_div₀ (sub_pos.mpr hδ.2)]
  constructor <;> intro h <;> linarith

-- `x_k` lies in `(0, 1]`, and its only atom is at one.
private lemma kthFractionLaw_real_Ioi_one (k : ℕ) (u δ : ℝ) :
    (kthFractionLaw k u δ).real (Ioi 1) = 0 := by
  rw [measureReal_def, kthFractionLaw_apply k u δ measurableSet_Ioi]
  simp [fractionKernel_Ioi_one]

private lemma kthFractionLaw_real_singleton_of_ne (k : ℕ) (u δ : ℝ) {m : ℝ} (hm : m ≠ 1) :
    (kthFractionLaw k u δ).real {m} = 0 := by
  rw [measureReal_def, kthFractionLaw_apply k u δ (measurableSet_singleton m)]
  simp [fractionKernel_singleton_of_ne _ _ hm]

-- The unique median of `x_k` is `min (1, (1 - e^(u (1 - 2 ^ (1 / k)))) / (1 - δ))`.
theorem isMedian_kthFractionLaw_iff {k : ℕ} (hk : 1 ≤ k) {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Ioo 0 1) (m : ℝ) :
    IsMedian (kthFractionLaw k u δ) m ↔
      m = min 1 ((1 - Real.exp (u * (1 - 2 ^ (1 / (k : ℝ))))) / (1 - δ)) := by
  set μ := kthFractionLaw k u δ with hμ
  set a := (1 - Real.exp (u * (1 - 2 ^ (1 / (k : ℝ))))) / (1 - δ) with ha
  have hδ' : δ ∈ Ioc 0 1 := ⟨hδ.1, hδ.2.le⟩
  have := isProbabilityMeasure_kthFractionLaw hk hu hδ'
  have ha0 : 0 < a := div_pos (sub_pos.mpr (median_threshold hk hu).1.2) (sub_pos.mpr hδ.2)
  have hle (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) := (kthFractionLaw_real_Iic_le_half_iff hk hu hδ hx).1
  have hlt (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) := (kthFractionLaw_real_Iic_le_half_iff hk hu hδ hx).2
  have hρ := half_le_kthFractionLaw_real_singleton_one_iff hk hu hδ
  have hIic_one : μ.real (Iic 1) = 1 := by
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, hμ,
      kthFractionLaw_real_Ioi_one, sub_zero]
  have hIic_ge (x : ℝ) (hx : 1 ≤ x) : μ.real (Iic x) = 1 :=
    le_antisymm measureReal_le_one (hIic_one ▸ measureReal_mono (Iic_subset_Iic.mpr hx))
  have hIic_neg (x : ℝ) (hx : x < 0) : μ.real (Iic x) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    calc μ.real (Iic x) ≤ μ.real (Iic 0) := measureReal_mono (Iic_subset_Iic.mpr hx.le)
      _ = 0 := by
        rw [hμ, kthFractionLaw_real_Iic_eq hk hu hδ' ⟨le_rfl, zero_lt_one⟩]
        simp [div_self hu.ne']
  have hIic_split (x : ℝ) : μ.real (Iic x) = μ.real (Iio x) + μ.real {x} := by
    rw [← Iio_union_right, measureReal_union (disjoint_singleton_right.mpr (lt_irrefl x))
      (measurableSet_singleton x)]
  have hIio (x : ℝ) (hx : x ≠ 1) : μ.real (Iio x) = μ.real (Iic x) := by
    rw [hIic_split x, hμ, kthFractionLaw_real_singleton_of_ne k u δ hx, add_zero]
  have hIio_one : μ.real (Iio 1) = 1 - μ.real {1} := by
    have := hIic_split 1
    rw [hIic_one] at this
    linarith
  have hIci (x : ℝ) : μ.real (Ici x) = 1 - μ.real (Iio x) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  have below (x : ℝ) (hx : x < min 1 a) : μ.real (Iic x) < 1 / 2 := by
    rcases lt_or_ge x 0 with h0 | h0
    · rw [hIic_neg x h0]; norm_num
    · exact (hlt x ⟨h0, hx.trans_le (min_le_left _ _)⟩).mpr (hx.trans_le (min_le_right _ _))
  have above (x : ℝ) (hx : min 1 a < x) : 1 / 2 < μ.real (Iio x) := by
    rcases lt_trichotomy x 1 with h1 | rfl | h1
    · have hax : a < x := by
        rcases le_total 1 a with h | h
        · rw [min_eq_left h] at hx; linarith
        · rwa [min_eq_right h] at hx
      rw [hIio x h1.ne]
      exact lt_of_not_ge fun h ↦ (not_le.mpr hax) ((hle x ⟨(ha0.trans hax).le, h1⟩).mp h)
    · have ha1 : a < 1 := by
        rcases le_total 1 a with h | h
        · rw [min_eq_left h] at hx; exact absurd hx (lt_irrefl 1)
        · rwa [min_eq_right h] at hx
      have : μ.real {1} < 1 / 2 := lt_of_not_ge fun h ↦ (not_le.mpr ha1) (hρ.mp h)
      rw [hIio_one]
      linarith
    · rw [hIio x h1.ne', hIic_ge x h1.le]; norm_num
  have at_min : IsMedian μ (min 1 a) := by
    rcases le_or_gt 1 a with h | h
    · rw [min_eq_left h]
      refine ⟨by rw [hIic_one]; norm_num, ?_⟩
      rw [hIci, hIio_one]
      linarith [hρ.mpr h]
    · rw [min_eq_right h.le]
      refine ⟨le_of_not_gt fun h' ↦ (lt_irrefl a) ((hlt a ⟨ha0.le, h⟩).mp h'), ?_⟩
      rw [hIci, hIio a h.ne]
      linarith [(hle a ⟨ha0.le, h⟩).mpr le_rfl]
  constructor
  · intro hm
    rcases lt_trichotomy m (min 1 a) with h | h | h
    · exact absurd hm.1 (not_le.mpr (below m h))
    · exact h
    · have h2 := hm.2
      rw [hIci] at h2
      linarith [above m h]
  · rintro rfl
    exact at_min

/-! ### Fixation in the cell tree -/

-- Birth times increase along descent when lifetimes are nonnegative.
private lemma birthTime_le_birthTime_append {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) (i : ℕ)
    (p : List Bool) : ∀ q : List Bool, birthTime b d ω i p ≤ birthTime b d ω i (q ++ p)
  | [] => le_rfl
  | _ :: q => by
    simp only [List.cons_append, birthTime]
    exact (birthTime_le_birthTime_append hbd ω i p q).trans
      (le_add_of_nonneg_right (lifetime_nonneg hbd ω _))

-- For `b + d > 0`, a cell is born no later than its descendants.
theorem birthTime_le_of_isDescendant {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) {c c' : Cell}
    (h : IsDescendant c c') : birthTime b d ω c.1 c.2 ≤ birthTime b d ω c'.1 c'.2 := by
  obtain ⟨h1, q, hq⟩ := h
  rw [h1, ← hq]
  exact birthTime_le_birthTime_append hbd ω c.1 c.2 q

-- If `c` is not a proper descendant of `c'`, some cell alive at arbitrarily late times descends
-- from `c`, and from some time on every living cell descends from `c'`, then from some time on
-- every living cell descends from `c`.
theorem eventually_isDescendant_of_eventually {N₀ : ℕ} {b d : ℝ} {ω : Noise} {c c' : Cell}
    (hcc' : IsDescendant c' c → c = c')
    (hsurv : ∃ᶠ t in atTop, ∃ e, IsAlive N₀ b d ω t e ∧ IsDescendant c e)
    (hfix : ∀ᶠ t in atTop, ∀ e, IsAlive N₀ b d ω t e → IsDescendant c' e) :
    ∀ᶠ t in atTop, ∀ e, IsAlive N₀ b d ω t e → IsDescendant c e := by
  obtain ⟨t, ⟨e, he, hce⟩, hfe⟩ := (hsurv.and_eventually hfix).exists
  have hc'e := hfe e he
  rcases List.suffix_or_suffix_of_suffix hce.2 hc'e.2 with h | h
  · exact hfix.mono fun s hs e' he' ↦
      ⟨(hs e' he').1.trans (hc'e.1.symm.trans hce.1), h.trans (hs e' he').2⟩
  · obtain rfl : c = c' := hcc' ⟨hce.1.symm.trans hc'e.1, h⟩
    exact hfix

-- The same with `c` born strictly before `c'`, for `b + d > 0`.
theorem eventually_isDescendant_of_birthTime_lt {N₀ : ℕ} {b d : ℝ} (hbd : 0 < b + d)
    {ω : Noise} {c c' : Cell}
    (hcc' : birthTime b d ω c.1 c.2 < birthTime b d ω c'.1 c'.2)
    (hsurv : ∃ᶠ t in atTop, ∃ e, IsAlive N₀ b d ω t e ∧ IsDescendant c e)
    (hfix : ∀ᶠ t in atTop, ∀ e, IsAlive N₀ b d ω t e → IsDescendant c' e) :
    ∀ᶠ t in atTop, ∀ e, IsAlive N₀ b d ω t e → IsDescendant c e :=
  eventually_isDescendant_of_eventually
    (fun h ↦ absurd (birthTime_le_of_isDescendant hbd ω h) (not_le.mpr hcc')) hsurv hfix

/-! ### The main theorem -/

/-- **Fixation probability of the `k`-th surviving passenger mutation** (Bozic, Gerold and Nowak
2016, Eqs. (1)–(2) and (18)–(22)). Let `0 < d < b`, `δ = d / b`, `u > 0` and let `k ≥ 1` be a
natural number. In a tumour grown from one cell whose cells divide at rate `b` and die at rate
`d`, one daughter cell receiving a new passenger mutation with probability `u` at each division,
the source approximates the population sizes at which passengers with surviving lineages arise by
a Poisson process of rate `u` on `[0, M]`, `M` being the final population size, taken large (its
integrals run over `[0, ∞)`), and the eventual cell fraction of a surviving passenger that arose
beside `z` other cells by the law `fractionKernel δ z`. In that approximation the law of the
eventual fraction `x_k` of the `k`-th surviving passenger is `μ = kthFractionLaw k u δ`, the
mixture of `fractionKernel δ z` over `z` distributed by the gamma law of shape `k` and rate `u`.
Then:

* for every measure space whose type `Ω` lies in the lowest universe (`Ω : Type`) and every
  Poisson process of rate `u` on `[0, ∞)` defined on it, a counting process that is almost surely
  `0` at time `0` and nondecreasing, with independent increments of Poisson law of mean
  `u (t - s)` over `(s, t]`, the first time at which it reaches `k` has the gamma law of shape `k`
  and rate `u`, whose density at `z ≥ 0` is `u (z u) ^ (k - 1) e^(-z u) / (k - 1)!`;
* at every natural `z`, `fractionKernel δ z` is `fractionLaw z δ`, which for `z ≥ 1` is the law
  of the eventual fraction of a surviving passenger that arose beside `z` other cells in the
  large-time model (`PassengerMutationFraction.eventual_passenger_fraction`), and the probability
  that `z` lineages of the birth–death process, each started from one cell, are all extinct by
  time `t` tends to `δ ^ z` as `t → ∞`; for every real `z ≥ 0`, `fractionKernel δ z` is a
  probability measure with `P(x = 1) = δ ^ z` and `P(x ≤ α) = 1 - (1 - α (1 - δ)) ^ z` for
  `0 ≤ α < 1`;
* `μ` is a probability measure, and the fixation probability of the `k`-th surviving passenger is
  `ρ_k = μ {1} = ∫₀^∞ u (z u) ^ (k - 1) e^(-z u) / (k - 1)! · δ ^ z dz = (u / (u - log δ)) ^ k`;
* fixation of a passenger implies fixation of each earlier passenger whose lineage survives. In
  the cell tree of the linear birth–death process with birth rate `b` and death rate `d` started
  from one cell (`BirthDeathTumourTree`, for every realization `ω` of its randomness), a passenger
  that arose in a cell is carried by that cell and its descendants. Let `c` and `c'` be cells,
  `c` born strictly before `c'`. If at arbitrarily late times some living cell is `c` or
  descends from `c`, and from some time on every living cell is `c'` or descends from `c'`, then
  from some time on every living cell is `c` or descends from `c`;
* for `0 ≤ α < 1`, `P(x_k ≤ α)` is
  `∫₀^∞ u (z u) ^ (k - 1) e^(-z u) / (k - 1)! · (1 - (1 - α (1 - δ)) ^ z) dz`, which equals
  `1 - (1 - log (1 - (1 - δ) α) / u) ^ (-k)`;
* `P(x_k ≤ α) → 1 - ρ_k` as `α → 1` from below;
* a real `m` is a median of `x_k`, that is, `P(x_k ≤ m) ≥ 1 / 2` and `P(x_k ≥ m) ≥ 1 / 2`, if and
  only if `m = min (1, (1 - e^(u (1 - 2 ^ (1 / k)))) / (1 - δ))`. -/
theorem fixation_kth_surviving_passenger {b d u : ℝ} (hd : 0 < d) (hdb : d < b) (hu : 0 < u)
    {k : ℕ} (hk : 1 ≤ k) :
    let δ := d / b
    let μ := kthFractionLaw k u δ
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ),
      IsPoissonProcess N u.toNNReal P →
        HasLaw (fun ω ↦ (PoissonProcess.hittingTime N k ω : ℝ)) (gammaMeasure k u) P) ∧
    (∀ z : ℝ, 0 ≤ z → gammaPDFReal k u z =
      u * (z * u) ^ (k - 1) * Real.exp (-(z * u)) / ((k - 1).factorial : ℝ)) ∧
    (∀ n : ℕ, fractionKernel δ n = fractionLaw n δ) ∧
    (∀ n : ℕ, Tendsto (fun t ↦ MathlibExt.Probability.LinearBirthDeath.extinctionProb b d t ^ n)
      atTop (𝓝 (δ ^ n))) ∧
    (∀ z : ℝ, 0 ≤ z → IsProbabilityMeasure (fractionKernel δ z) ∧
      (fractionKernel δ z).real {1} = δ ^ z ∧
      ∀ α ∈ Ico (0 : ℝ) 1, (fractionKernel δ z).real (Iic α) = 1 - (1 - α * (1 - δ)) ^ z) ∧
    IsProbabilityMeasure μ ∧
    μ.real {1} = ∫ z in Ioi 0,
      u * (z * u) ^ (k - 1) * Real.exp (-(z * u)) / ((k - 1).factorial : ℝ) * δ ^ z ∧
    ∫ z in Ioi 0, u * (z * u) ^ (k - 1) * Real.exp (-(z * u)) / ((k - 1).factorial : ℝ) * δ ^ z =
      (u / (u - Real.log δ)) ^ k ∧
    (∀ (ω : Noise) (c c' : Cell), birthTime b d ω c.1 c.2 < birthTime b d ω c'.1 c'.2 →
      (∃ᶠ t in atTop, ∃ e, IsAlive 1 b d ω t e ∧ IsDescendant c e) →
      (∀ᶠ t in atTop, ∀ e, IsAlive 1 b d ω t e → IsDescendant c' e) →
      ∀ᶠ t in atTop, ∀ e, IsAlive 1 b d ω t e → IsDescendant c e) ∧
    (∀ α ∈ Ico (0 : ℝ) 1, μ.real (Iic α) = ∫ z in Ioi 0,
      u * (z * u) ^ (k - 1) * Real.exp (-(z * u)) / ((k - 1).factorial : ℝ) *
        (1 - (1 - α * (1 - δ)) ^ z)) ∧
    (∀ α ∈ Ico (0 : ℝ) 1,
      μ.real (Iic α) = 1 - (1 - Real.log (1 - (1 - δ) * α) / u) ^ (-(k : ℤ))) ∧
    Tendsto (fun α ↦ μ.real (Iic α)) (𝓝[<] 1) (𝓝 (1 - μ.real {1})) ∧
    ∀ m, IsMedian μ m ↔ m = min 1 ((1 - Real.exp (u * (1 - 2 ^ (1 / (k : ℝ))))) / (1 - δ)) := by
  intro δ μ
  have hb : 0 < b := hd.trans hdb
  have hδ : δ ∈ Ioo 0 1 := ⟨div_pos hd hb, (div_lt_one hb).mpr hdb⟩
  have hδ' : δ ∈ Ioc 0 1 := ⟨hδ.1, hδ.2.le⟩
  have hdens (f : ℝ → ℝ) : ∫ z, f z ∂gammaMeasure k u = ∫ z in Ioi 0,
      u * (z * u) ^ (k - 1) * Real.exp (-(z * u)) / ((k - 1).factorial : ℝ) * f z := by
    rw [integral_gammaMeasure_eq_setIntegral_Ioi (gamma_shape_pos hk) hu]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [gammaPDFReal_natCast hk u (le_of_lt hz), mul_comm z u]
  refine ⟨fun Ω _ P N hN ↦ ?_, fun z hz ↦ ?_, fractionKernel_natCast δ,
    fun n ↦ tendsto_extinctionProb_pow hd.le hdb n,
    fun z hz ↦ ⟨isProbabilityMeasure_fractionKernel hz hδ', ?_, fun α hα ↦ ?_⟩,
    isProbabilityMeasure_kthFractionLaw hk hu hδ', ?_, ?_,
    fun ω c c' h ↦ eventually_isDescendant_of_birthTime_lt (by linarith) h, fun α hα ↦ ?_,
    fun α hα ↦ ?_, tendsto_kthFractionLaw_real_Iic hk hu hδ', isMedian_kthFractionLaw_iff hk hu hδ⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [Real.coe_toNNReal _ hu.le] using hN.hasLaw_hittingTime (Real.toNNReal_pos.mpr hu) n
  · rw [gammaPDFReal_natCast hk u hz, mul_comm z u]
  · rw [measureReal_def, fractionKernel_singleton_one,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.1.le z)]
  · have hq0 : 0 ≤ 1 - α * (1 - δ) := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
    have hq1 : 1 - α * (1 - δ) ≤ 1 := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
    rw [measureReal_def, fractionKernel_Iic hz ⟨hδ.1.le, hδ.2.le⟩ hα,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.rpow_le_one hq0 hq1 hz))]
  · rw [kthFractionLaw_real_singleton_one hk hu hδ', hdens]
  · rw [← hdens, integral_rpow_gamma hk hu hδ']
  · rw [kthFractionLaw_real_Iic hk hu hδ' hα, hdens]
  · have hq0 : 0 < 1 - α * (1 - δ) := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
    have hq1 : 1 - α * (1 - δ) ≤ 1 := by nlinarith [hδ.1, hδ.2, hα.1, hα.2]
    rw [kthFractionLaw_real_Iic_eq hk hu hδ' hα, mul_comm (1 - δ) α,
      div_sub_pow_eq_zpow hu ((Real.log_nonpos hq0.le hq1).trans_lt hu) k]

end Domains.Biology.CancerGenomics.SurvivingPassengerFixation
