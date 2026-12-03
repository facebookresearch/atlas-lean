/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Copula.Archimedean
public import MathlibExt.Probability.Copula.Basic
public import MathlibExt.Probability.Statistics.Survival.PetersonBounds
public import Mathlib.Probability.Kernel.Disintegration.CondCDF
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Observed-data density under copula-dependent censoring

WIP
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

open MeasureTheory ProbabilityTheory Set Filter Topology MathlibExt.Probability
open scoped ENNReal

/-! ### Lebesgue differentiation and continuity of `x ↦ ∫_{(-∞, x]} g` -/

-- For an integrable `g`, `x ↦ ∫_{(-∞, x]} g` has derivative `g x` at almost every `x`.
private theorem ae_hasDerivAt_integral_Iic {g : ℝ → ℝ} (hg : Integrable g) :
    ∀ᵐ x, HasDerivAt (fun x => ∫ t in Iic x, g t) (g x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with x hx
  have h : (fun x => ∫ t in Iic x, g t) =
      fun x => (∫ t in Iic (0 : ℝ), g t) + ∫ t in (0 : ℝ)..x, g t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
    ring
  rw [h]
  exact (hx 0).const_add _

-- For an integrable `g`, `x ↦ ∫_{(-∞, x]} g` is continuous.
private theorem continuous_integral_Iic {g : ℝ → ℝ} (hg : Integrable g) :
    Continuous fun x => ∫ t in Iic x, g t := by
  have h : (fun x => ∫ t in Iic x, g t) =
      fun x => (∫ t in Iic (0 : ℝ), g t) + ∫ t in (0 : ℝ)..x, g t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
    ring
  rw [h]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable) 0)

-- Two functions continuous at `c` that agree at every rational agree at `c`.
private theorem eq_of_continuousAt_of_forall_rat {φ₁ φ₂ : ℝ → ℝ} {c : ℝ} (h₁ : ContinuousAt φ₁ c)
    (h₂ : ContinuousAt φ₂ c) (h : ∀ q : ℚ, φ₁ q = φ₂ q) : φ₁ c = φ₂ c := by
  set s := range ((↑) : ℚ → ℝ)
  have : (𝓝[s] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (Rat.denseRange_cast c)
  have t1 : Tendsto φ₁ (𝓝[s] c) (𝓝 (φ₁ c)) := h₁.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto φ₁ (𝓝[s] c) (𝓝 (φ₂ c)) := by
    refine (h₂.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨q, rfl⟩ := hx
    exact (h q).symm
  exact tendsto_nhds_unique t1 t2

/-! ### The joint density -/

-- The real version of the joint density `dμ / d(Lebesgue)` of a measure on `ℝ × ℝ`.
private noncomputable def dens (μ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  (μ.rnDeriv volume p).toReal

private theorem dens_nonneg (μ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) : 0 ≤ dens μ p :=
  ENNReal.toReal_nonneg

private theorem measurable_dens (μ : Measure (ℝ × ℝ)) : Measurable (dens μ) :=
  (Measure.measurable_rnDeriv μ volume).ennreal_toReal

private theorem integrable_dens (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (dens μ) ((volume : Measure ℝ).prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact Measure.integrable_toReal_rnDeriv

private theorem measureReal_eq_setIntegral_dens {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (S : Set (ℝ × ℝ)) : μ.real S = ∫ p in S, dens μ p := by
  rw [Measure.volume_eq_prod] at hμ ⊢
  rw [← Measure.setIntegral_toReal_rnDeriv hμ S]
  rfl

private theorem measureReal_prod_eq_integral_dens {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (A B : Set ℝ) :
    μ.real (A ×ˢ B) = ∫ t in A, ∫ c in B, dens μ (t, c) := by
  rw [measureReal_eq_setIntegral_dens hμ, Measure.volume_eq_prod]
  exact setIntegral_prod _ (integrable_dens μ).integrableOn

-- For almost every `t`, the section `c ↦ dens μ (t, c)` is integrable.
private theorem ae_integrable_dens_section (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    ∀ᵐ t, Integrable fun c => dens μ (t, c) :=
  (integrable_dens μ).prod_right_ae

-- The section integrals `t ↦ ∫_B dens μ (t, c) dc` are integrable.
private theorem integrable_integral_dens (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (B : Set ℝ) :
    Integrable fun t => ∫ c in B, dens μ (t, c) := by
  have h : Integrable (dens μ) ((volume : Measure ℝ).prod (volume.restrict B)) :=
    (integrable_dens μ).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact h.integral_prod_left

-- A real marginal density, as an integrable function whose set integrals are the masses.
private theorem integrable_of_withDensity {m : Measure ℝ} [IsFiniteMeasure m] {g : ℝ → ℝ}
    (hg0 : ∀ t, 0 ≤ g t) (hgm : Measurable g)
    (hm : m = volume.withDensity fun t => ENNReal.ofReal (g t)) : Integrable g := by
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0), ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, ← hm]
  exact measure_lt_top m univ

private theorem measureReal_eq_setIntegral_of_withDensity {m : Measure ℝ} [IsFiniteMeasure m]
    {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t) (hgm : Measurable g)
    (hm : m = volume.withDensity fun t => ENNReal.ofReal (g t)) {A : Set ℝ} (hA : MeasurableSet A) :
    m.real A = ∫ t in A, g t := by
  rw [measureReal_def, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0)
    hgm.aestronglyMeasurable, hm, withDensity_apply _ hA]

-- The section integral of the joint density is the marginal density, almost everywhere.
private theorem ae_integral_dens_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    {fT : ℝ → ℝ} (hfT0 : ∀ t, 0 ≤ fT t) (hfTm : Measurable fT)
    (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t)) :
    ∀ᵐ t, ∫ c, dens μ (t, c) = fT t := by
  have hint : Integrable fT := integrable_of_withDensity hfT0 hfTm hfT
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume) (fun s _ _ => ?_) (fun s _ _ => ?_)
    (fun s hs _ => ?_)
  · have h := integrable_integral_dens μ univ
    simp only [Measure.restrict_univ] at h
    exact h.integrableOn
  · exact hint.integrableOn
  · rw [← measureReal_eq_setIntegral_of_withDensity hfT0 hfTm hfT hs, measureReal_def,
      Measure.fst_apply hs, ← prod_univ, ← measureReal_def, measureReal_prod_eq_integral_dens hμ]
    simp

/-! ### Null sets from the probability integral transform -/

-- A probability measure with a density has a continuous distribution function.
private theorem continuous_cdf_of_withDensity {m : Measure ℝ} [IsProbabilityMeasure m] {g : ℝ → ℝ}
    (hm : m = volume.withDensity fun t => ENNReal.ofReal (g t)) : Continuous (cdf m) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero m x).2 ?_
  rw [hm]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

-- A continuous distribution function lies in `(0, 1)` almost surely.
private theorem measure_cdf_notMem_Ioo {m : Measure ℝ} [IsProbabilityMeasure m]
    (hm : Continuous (cdf m)) : m {x | cdf m x ∉ Ioo (0 : ℝ) 1} = 0 := by
  have h := congrArg (fun ν : Measure ℝ => ν (Ioo (0 : ℝ) 1)ᶜ) (map_cdf_eq_uniform m hm)
  simp only [Measure.map_apply (monotone_cdf m).measurable measurableSet_Ioo.compl,
    Measure.restrict_apply measurableSet_Ioo.compl] at h
  change m ((fun x => cdf m x) ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0
  rw [h]
  refine measure_mono_null (t := {0, 1}) ?_ ((Set.toFinite _).measure_zero _)
  rintro x ⟨hx, hx'⟩
  simp only [mem_compl_iff, mem_Ioo, not_and, not_lt] at hx
  simp only [mem_Icc] at hx'
  rcases eq_or_lt_of_le hx'.1 with h0 | h0
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm hx'.2 (hx h0))

-- A density vanishes almost everywhere where the distribution function is `0` or `1`.
private theorem ae_eq_zero_of_cdf_notMem_Ioo {m : Measure ℝ} [IsProbabilityMeasure m] {g : ℝ → ℝ}
    (hg0 : ∀ t, 0 ≤ g t) (hgm : Measurable g)
    (hm : m = volume.withDensity fun t => ENNReal.ofReal (g t)) :
    ∀ᵐ t, cdf m t ∉ Ioo (0 : ℝ) 1 → g t = 0 := by
  have hE : MeasurableSet {x | cdf m x ∉ Ioo (0 : ℝ) 1} :=
    (monotone_cdf m).measurable measurableSet_Ioo.compl
  have h2 : ∫⁻ t in {x | cdf m x ∉ Ioo (0 : ℝ) 1}, ENNReal.ofReal (g t) = 0 := by
    rw [← withDensity_apply _ hE, ← hm]
    exact measure_cdf_notMem_Ioo (continuous_cdf_of_withDensity hm)
  filter_upwards [(setLIntegral_eq_zero_iff hE hgm.ennreal_ofReal).1 h2] with t ht ht'
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 (ht ht')) (hg0 t)

-- For almost every `t`, the section of the joint density carries no mass where the second
-- distribution function is `0` or `1`.
private theorem ae_setIntegral_dens_cdf_snd_notMem {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hC : Continuous (cdf μ.snd)) :
    ∀ᵐ t, ∫ c in {c | cdf μ.snd c ∉ Ioo (0 : ℝ) 1}, dens μ (t, c) = 0 := by
  set E := {c | cdf μ.snd c ∉ Ioo (0 : ℝ) 1}
  have hE : MeasurableSet E := (monotone_cdf _).measurable measurableSet_Ioo.compl
  have h0 : ∫ t, ∫ c in E, dens μ (t, c) = 0 := by
    have h := measureReal_prod_eq_integral_dens hμ univ E
    rw [setIntegral_univ] at h
    rw [← h, measureReal_def, univ_prod, ← Measure.snd_apply hE, measure_cdf_notMem_Ioo hC,
      ENNReal.toReal_zero]
  have hnn : 0 ≤ fun t => ∫ c in E, dens μ (t, c) := fun t =>
    setIntegral_nonneg hE fun c _ => dens_nonneg μ _
  exact (integral_eq_zero_iff_of_nonneg hnn (integrable_integral_dens μ E)).1 h0

/-! ### Sections of a copula -/

-- The sections `u ↦ 𝒞 u v` are differentiable inside `(0, 1)`, at the boundary heights `v = 0`
-- and `v = 1` too, where they are `0` and the identity.
private theorem differentiableAt_copula_section {𝒞 : ℝ → ℝ → ℝ} (h𝒞 : IsCopula 𝒞)
    (hd : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun u' => 𝒞 u' v) u)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun u' => 𝒞 u' v) u := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · have h : (fun u' => 𝒞 u' 0) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu' using
        h𝒞.zero_right u' ⟨hu'.1.le, hu'.2.le⟩
    exact (differentiableAt_const 0).congr_of_eventuallyEq h
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · have h : (fun u' => 𝒞 u' 1) =ᶠ[𝓝 u] fun u' => u' := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu' using
        h𝒞.one_right u' ⟨hu'.1.le, hu'.2.le⟩
    exact differentiableAt_id.congr_of_eventuallyEq h
  exact hd u hu v ⟨hv0, hv1⟩

-- `h(0 | u) = 0` inside the square.
private theorem deriv_copula_zero {𝒞 : ℝ → ℝ → ℝ} (h𝒞 : IsCopula 𝒞) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : deriv (fun u' => 𝒞 u' 0) u = 0 := by
  have h : (fun u' => 𝒞 u' 0) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu' using h𝒞.zero_right u' ⟨hu'.1.le, hu'.2.le⟩
  rw [h.deriv_eq, deriv_const]

-- `h(1 | u) = 1` inside the square.
private theorem deriv_copula_one {𝒞 : ℝ → ℝ → ℝ} (h𝒞 : IsCopula 𝒞) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : deriv (fun u' => 𝒞 u' 1) u = 1 := by
  have h : (fun u' => 𝒞 u' 1) =ᶠ[𝓝 u] fun u' => u' := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu' using h𝒞.one_right u' ⟨hu'.1.le, hu'.2.le⟩
  rw [h.deriv_eq, deriv_id'']

/-! ### The section integrals of the joint density -/

section Sections

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {fT : ℝ → ℝ}
  (hfT0 : ∀ t, 0 ≤ fT t) (hfTm : Measurable fT)
  (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t)) {𝒞 : ℝ → ℝ → ℝ}
  (h𝒞 : IsCopula 𝒞) (hμ𝒞 : ∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c))
  (hd : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun u' => 𝒞 u' v) u)
include hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd

-- For each `c`, for almost every `t`:
-- `∫_{(-∞, c]} f(t, c') dc' = ∂_u 𝒞(F_T(t), F_C(c)) f_T(t)`.
private theorem ae_integral_dens_Iic_eq (c : ℝ) :
    ∀ᵐ t, ∫ c' in Iic c, dens μ (t, c') =
      deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t) * fT t := by
  have hintT : Integrable fT := integrable_of_withDensity hfT0 hfTm hfT
  have hcdfT : (fun x => cdf μ.fst x) = fun x => ∫ t in Iic x, fT t := by
    funext x
    rw [cdf_eq_real, measureReal_eq_setIntegral_of_withDensity hfT0 hfTm hfT measurableSet_Iic]
  have hK : (fun x => ∫ t in Iic x, ∫ c' in Iic c, dens μ (t, c')) =
      (fun u => 𝒞 u (cdf μ.snd c)) ∘ fun x => cdf μ.fst x := by
    funext x
    rw [← measureReal_prod_eq_integral_dens hμ, hμ𝒞]
    rfl
  filter_upwards [ae_hasDerivAt_integral_Iic hintT,
    ae_hasDerivAt_integral_Iic (integrable_integral_dens μ (Iic c)),
    ae_eq_zero_of_cdf_notMem_Ioo hfT0 hfTm hfT, ae_integral_dens_eq hμ hfT0 hfTm hfT,
    ae_integrable_dens_section μ] with t hFT hK' hzero htot hsec
  by_cases ht : cdf μ.fst t ∈ Ioo (0 : ℝ) 1
  · have hv : cdf μ.snd c ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
    have hdiff := differentiableAt_copula_section h𝒞 hd ht hv
    rw [← hcdfT] at hFT
    rw [hK] at hK'
    exact hK'.unique (hdiff.hasDerivAt.comp t hFT)
  · have h0 := hzero ht
    rw [h0, mul_zero]
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Iic fun _ _ => dens_nonneg μ _)
    calc ∫ c' in Iic c, dens μ (t, c') ≤ ∫ c', dens μ (t, c') :=
          setIntegral_le_integral hsec (Eventually.of_forall fun _ => dens_nonneg μ _)
      _ = 0 := by rw [htot, h0]

-- With continuous first partial derivatives inside the square, the identity of
-- `ae_integral_dens_Iic_eq` holds for almost every `t` simultaneously for all `c`.
private theorem ae_forall_integral_dens_Iic_eq (hC : Continuous (cdf μ.snd))
    (hcont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => 𝒞 u p.2) p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    ∀ᵐ t, ∀ c, ∫ c' in Iic c, dens μ (t, c') =
      deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t) * fT t := by
  filter_upwards [ae_all_iff.2 fun q : ℚ =>
      ae_integral_dens_Iic_eq hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd (q : ℝ),
    ae_eq_zero_of_cdf_notMem_Ioo hfT0 hfTm hfT, ae_integral_dens_eq hμ hfT0 hfTm hfT,
    ae_integrable_dens_section μ, ae_setIntegral_dens_cdf_snd_notMem hμ hC]
    with t hq hzero htot hsec hE c
  set E := {c | cdf μ.snd c ∉ Ioo (0 : ℝ) 1}
  by_cases ht : cdf μ.fst t ∈ Ioo (0 : ℝ) 1
  swap
  · have h0 := hzero ht
    rw [h0, mul_zero]
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Iic fun _ _ => dens_nonneg μ _)
    calc ∫ c' in Iic c, dens μ (t, c') ≤ ∫ c', dens μ (t, c') :=
          setIntegral_le_integral hsec (Eventually.of_forall fun _ => dens_nonneg μ _)
      _ = 0 := by rw [htot, h0]
  have hEle : ∀ S ⊆ E, MeasurableSet S → ∫ c' in S, dens μ (t, c') = 0 := by
    intro S hS hSm
    refine le_antisymm ?_ (setIntegral_nonneg hSm fun _ _ => dens_nonneg μ _)
    calc ∫ c' in S, dens μ (t, c') ≤ ∫ c' in E, dens μ (t, c') :=
          setIntegral_mono_set hsec.integrableOn
            (Eventually.of_forall fun _ => dens_nonneg μ _) (Eventually.of_forall hS)
      _ = 0 := hE
  rcases eq_or_lt_of_le (cdf_nonneg μ.snd c) with hc0 | hc0
  · rw [← hc0, deriv_copula_zero h𝒞 ht, zero_mul]
    refine hEle (Iic c) (fun x hx => ?_) measurableSet_Iic
    have h1 : cdf μ.snd x ≤ 0 := hc0 ▸ monotone_cdf _ hx
    exact fun hx' => absurd hx'.1 (not_lt.2 h1)
  rcases eq_or_lt_of_le (cdf_le_one μ.snd c) with hc1 | hc1
  · rw [hc1, deriv_copula_one h𝒞 ht, one_mul, ← htot]
    have hIoi := hEle (Ioi c) (fun x hx => ?_) measurableSet_Ioi
    · rw [← integral_add_compl measurableSet_Iic hsec, compl_Iic, hIoi, add_zero]
    · have h1 : 1 ≤ cdf μ.snd x := hc1 ▸ monotone_cdf _ (le_of_lt hx)
      exact fun hx' => absurd hx'.2 (not_lt.2 h1)
  have hv : cdf μ.snd c ∈ Ioo (0 : ℝ) 1 := ⟨hc0, hc1⟩
  refine eq_of_continuousAt_of_forall_rat (φ₁ := fun c => ∫ c' in Iic c, dens μ (t, c'))
    (φ₂ := fun c => deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t) * fT t)
    (continuous_integral_Iic hsec).continuousAt ?_ hq
  have hca : ContinuousAt (fun p : ℝ × ℝ => deriv (fun u => 𝒞 u p.2) p.1)
      (cdf μ.fst t, cdf μ.snd c) :=
    hcont.continuousAt (prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioo_mem_nhds hv.1 hv.2))
  have hpair : ContinuousAt (fun c => (cdf μ.fst t, cdf μ.snd c)) c :=
    continuousAt_const.prodMk hC.continuousAt
  exact (ContinuousAt.comp_of_eq hca hpair rfl).mul continuousAt_const

end Sections

/-! ### The observed data -/

-- The diagonal of `ℝ × ℝ` is Lebesgue-null.
private theorem volume_diagonal : (volume : Measure (ℝ × ℝ)) {p | p.1 = p.2} = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x => by
    ext y
    simp [eq_comm]
  simp only [h, Real.volume_singleton, lintegral_zero]

-- A measure with a joint density gives the diagonal mass `0`.
private theorem measure_diagonal_eq_zero {μ : Measure (ℝ × ℝ)} (hμ : μ ≪ volume) :
    μ {p | p.1 = p.2} = 0 :=
  hμ volume_diagonal

-- The observed-failure event `{Y ∈ B, Δ = 1}` is `{T ∈ B, T ≤ C}`.
private theorem censoredObsMap_preimage_true (B : Set ℝ) :
    censoredObsMap ⁻¹' (B ×ˢ {true}) = {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} := by
  ext ⟨t, c⟩
  simp only [censoredObsMap, obsTime, mem_preimage, mem_prod, mem_singleton_iff,
    decide_eq_true_eq, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [min_eq_left h2] at h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [min_eq_left h2], h2⟩

-- The observed-censoring event `{Y ∈ B, Δ = 0}` is `{C ∈ B, C < T}`.
private theorem censoredObsMap_preimage_false (B : Set ℝ) :
    censoredObsMap ⁻¹' (B ×ˢ {false}) = {p : ℝ × ℝ | p.2 ∈ B ∧ p.2 < p.1} := by
  ext ⟨t, c⟩
  simp only [censoredObsMap, obsTime, mem_preimage, mem_prod, mem_singleton_iff,
    decide_eq_false_iff_not, not_le, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [min_eq_right h2.le] at h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [min_eq_right h2.le], h2⟩

-- `F_Y(y) = F_T(y) + F_C(y) - 𝒞(F_T(y), F_C(y))` for any joint law and any copula of it.
private theorem cdf_map_min {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {𝒞 : ℝ → ℝ → ℝ}
    (hμ𝒞 : ∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c)) (y : ℝ) :
    cdf (μ.map fun p => min p.1 p.2) y =
      cdf μ.fst y + cdf μ.snd y - 𝒞 (cdf μ.fst y) (cdf μ.snd y) := by
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := measurable_fst.min measurable_snd
  have : IsProbabilityMeasure (μ.map fun p : ℝ × ℝ => min p.1 p.2) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hset : (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Iic y = (Iic y ×ˢ univ) ∪ (univ ×ˢ Iic y) := by
    ext ⟨t, c⟩
    simp [min_le_iff]
  have hinter : (Iic y ×ˢ univ) ∩ (univ ×ˢ Iic y) = Iic y ×ˢ Iic y := by
    ext ⟨t, c⟩
    simp
  have hU := measureReal_union_add_inter (μ := μ) (s := Iic y ×ˢ univ)
    (MeasurableSet.univ.prod measurableSet_Iic)
  rw [hinter, hμ𝒞] at hU
  have hT : cdf μ.fst y = μ.real (Iic y ×ˢ univ) := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, Measure.fst_apply measurableSet_Iic,
      prod_univ]
  have hC : cdf μ.snd y = μ.real (univ ×ˢ Iic y) := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, Measure.snd_apply measurableSet_Iic,
      univ_prod]
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic, ← measureReal_def, hset]
  linarith

section Observed

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {fT : ℝ → ℝ}
  (hfT0 : ∀ t, 0 ≤ fT t) (hfTm : Measurable fT)
  (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t)) {𝒞 : ℝ → ℝ → ℝ}
  (h𝒞 : IsCopula 𝒞) (hμ𝒞 : ∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c))
  (hd : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun u' => 𝒞 u' v) u)
include hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd

-- The observed-failure sub-distribution has density `(1 - h_{C|T}(F_C(y) | F_T(y))) f_T(y)`, a
-- nonnegative function almost everywhere.
private theorem jointCensoredObsLaw_prod_true_aux (hC : Continuous (cdf μ.snd))
    (hcont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => 𝒞 u p.2) p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    (∀ᵐ y, 0 ≤ (1 - deriv (fun u => 𝒞 u (cdf μ.snd y)) (cdf μ.fst y)) * fT y) ∧
      ∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {true}) =
        ∫⁻ y in B, ENNReal.ofReal ((1 - deriv (fun u => 𝒞 u (cdf μ.snd y)) (cdf μ.fst y)) * fT y) := by
  set D := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  -- `J t = ∫_{[t, ∞)} f(t, c) dc`, an integrable function of `t`.
  set J : ℝ → ℝ := fun t => ∫ c, D.indicator (dens μ) (t, c)
  have hJi : Integrable J := by
    have := ((integrable_dens μ).indicator hD).integral_prod_left
    exact this
  have hJ : ∀ t, J t = ∫ c in Ici t, dens μ (t, c) := fun t => by
    rw [← integral_indicator measurableSet_Ici]
    rfl
  -- `J = (1 - h) f_T` almost everywhere.
  have hJeq : ∀ᵐ t, J t = (1 - deriv (fun u => 𝒞 u (cdf μ.snd t)) (cdf μ.fst t)) * fT t := by
    filter_upwards [ae_forall_integral_dens_Iic_eq hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd hC hcont,
      ae_integral_dens_eq hμ hfT0 hfTm hfT, ae_integrable_dens_section μ] with t ht htot hsec
    rw [hJ, integral_Ici_eq_integral_Ioi, ← compl_Iic, setIntegral_compl measurableSet_Iic hsec,
      htot, ht t]
    ring
  have hJ0 : ∀ t, 0 ≤ J t := fun t =>
    integral_nonneg fun c => indicator_nonneg (fun p _ => dens_nonneg μ p) _
  refine ⟨?_, fun B hB => ?_⟩
  · filter_upwards [hJeq] with t ht
    rw [← ht]
    exact hJ0 t
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} :=
    (measurable_fst hB).inter hD
  have hμS : μ.real {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} = ∫ t in B, J t := by
    rw [measureReal_eq_setIntegral_dens hμ, Measure.volume_eq_prod, ← integral_indicator hS,
      integral_prod _ ((integrable_dens μ).indicator hS), ← integral_indicator hB]
    congr 1
    funext t
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht]
      simp only [J]
      congr 1
      funext c
      by_cases h : t ≤ c
      · rw [indicator_of_mem (show (t, c) ∈ {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} from ⟨ht, h⟩),
          indicator_of_mem (show (t, c) ∈ D from h)]
      · rw [indicator_of_notMem (show (t, c) ∉ {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} from
          fun (h' : t ∈ B ∧ t ≤ c) => h h'.2), indicator_of_notMem (show (t, c) ∉ D from h)]
    · rw [indicator_of_notMem ht]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun c => ?_)
      exact indicator_of_notMem (fun (h' : t ∈ B ∧ t ≤ c) => ht h'.1) _
  rw [jointCensoredObsLaw, Measure.map_apply measurable_censoredObsMap
    (hB.prod (measurableSet_singleton true)), censoredObsMap_preimage_true,
    ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, hμS,
    integral_congr_ae (ae_restrict_of_ae hJeq),
    ofReal_integral_eq_lintegral_ofReal ((hJi.congr hJeq).integrableOn)]
  filter_upwards [ae_restrict_of_ae hJeq] with t ht
  rw [← ht]
  exact hJ0 t

-- The conditional distribution function of `C` given `T = t` is `h_{C|T}(F_C(c) | F_T(t))`.
private theorem ae_condCDF_eq (c : ℝ) :
    ∀ᵐ t ∂μ.fst, condCDF μ t c = deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t) := by
  set H : ℝ → ℝ := fun t => deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t)
  have hHm : Measurable H := (measurable_deriv _).comp (monotone_cdf _).measurable
  have hac : μ.fst ≪ volume := hfT ▸ withDensity_absolutelyContinuous _ _
  have hG := ae_integral_dens_Iic_eq hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd c
  -- `f_T > 0` almost surely.
  have hpos : ∀ᵐ t ∂μ.fst, 0 < fT t := by
    have hZ : MeasurableSet {t | fT t = 0} := hfTm (measurableSet_singleton 0)
    have h0 : μ.fst {t | fT t = 0} = 0 := by
      rw [hfT, withDensity_apply _ hZ]
      refine setLIntegral_eq_zero_iff hZ hfTm.ennreal_ofReal |>.2 ?_
      exact Eventually.of_forall fun t ht => by simp [show fT t = 0 from ht]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht
    exact lt_of_le_of_ne (hfT0 t) (Ne.symm ht)
  -- `H ≥ 0` almost surely.
  have hH0 : ∀ᵐ t ∂μ.fst, 0 ≤ H t := by
    filter_upwards [hac.ae_le hG, hpos] with t ht htpos
    have h1 : 0 ≤ H t * fT t := ht ▸ setIntegral_nonneg measurableSet_Iic fun _ _ => dens_nonneg μ _
    exact nonneg_of_mul_nonneg_left h1 htpos
  have hint : ∀ s, MeasurableSet s → ∫⁻ t in s, ENNReal.ofReal (H t) ∂μ.fst = μ (s ×ˢ Iic c) := by
    intro s hs
    rw [hfT, setLIntegral_withDensity_eq_setLIntegral_mul _ hfTm.ennreal_ofReal
      hHm.ennreal_ofReal hs]
    have hGi : Integrable fun t => ∫ c' in Iic c, dens μ (t, c') := integrable_integral_dens μ _
    calc ∫⁻ t in s, ((fun t => ENNReal.ofReal (fT t)) * fun t => ENNReal.ofReal (H t)) t
        = ∫⁻ t in s, ENNReal.ofReal (∫ c' in Iic c, dens μ (t, c')) := by
          refine setLIntegral_congr_fun_ae hs ?_
          filter_upwards [hG] with t ht _
          simp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (hfT0 t), ht, mul_comm]
      _ = ENNReal.ofReal (∫ t in s, ∫ c' in Iic c, dens μ (t, c')) :=
          (ofReal_integral_eq_lintegral_ofReal hGi.integrableOn
            (Eventually.of_forall fun t =>
              setIntegral_nonneg measurableSet_Iic fun _ _ => dens_nonneg μ _)).symm
      _ = μ (s ×ˢ Iic c) := by
          rw [← measureReal_prod_eq_integral_dens hμ, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hae : (fun t => ENNReal.ofReal (condCDF μ t c)) =ᵐ[μ.fst] fun t => ENNReal.ofReal (H t) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (measurable_condCDF μ c).ennreal_ofReal hHm.ennreal_ofReal fun s hs _ => ?_
    rw [setLIntegral_condCDF μ c hs, hint s hs]
  filter_upwards [hae, hH0] with t ht hHt
  exact (ENNReal.ofReal_eq_ofReal_iff (condCDF_nonneg μ t c) hHt).1 ht

end Observed

end MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime
