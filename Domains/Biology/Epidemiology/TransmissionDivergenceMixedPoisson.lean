/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.L2Space
import MathlibExt.Probability.Distributions.Gamma

/-!
# Transmission divergence as a mixed Poisson count

This module proves that the transmission divergence of a transmission pair is a mixed
Poisson count: `transmissionDivergenceLaw` mixes the Poisson kernel over the
generation-time law, and `transmission_divergence_mixed_poisson` gives its mean,
variance, zero-class probability, gamma special case and within-host-diversity
comparison.

Source: F. Campbell, C. Strang, N. Ferguson, A. Cori and T. Jombart, "When are pathogen
genome sequences informative of transmission events?", PLoS Pathogens 14 (2018), e1006885,
https://doi.org/10.1371/journal.ppat.1006885.
-/

@[expose] public section

namespace WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The mixed-Poisson law of the transmission divergence: the generation-time law `W` mixed over
the Poisson kernel `g ↦ Poisson(L * M * g)`, with genome length `L` and per-site per-day
mutation rate `M`.
The theorem `transmission_divergence_mixed_poisson` states that it is the marginal law of
`K` when `K | G ~ Poisson(L * M * G)` and `G ~ W`. -/
noncomputable def transmissionDivergenceLaw (W : Measure ℝ) (L M : ℝ) : Measure ℕ :=
  W.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))

/-- First moment of the exponential series. -/
private lemma hasSum_pow_div_factorial_mul (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / Nat.factorial n * (n : ℝ)) (r * Real.exp r) := by
  have hbase : HasSum (fun n : ℕ => r * (r ^ n / Nat.factorial n)) (r * Real.exp r) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).mul_left r
    simpa [Real.exp_eq_exp_ℝ] using h
  have hfact : ∀ n : ℕ, ((Nat.factorial (n + 1) : ℕ) : ℝ)
      = (((n + 1 : ℕ) : ℝ)) * (Nat.factorial n : ℝ) := by
    intro n
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hterm : ∀ n : ℕ, r * (r ^ n / Nat.factorial n)
      = r ^ (n + 1) / Nat.factorial (n + 1) * (((n + 1 : ℕ)) : ℝ) := by
    intro n
    have h1 : (((n + 1 : ℕ)) : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      linarith
    have h2 : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfact n, pow_succ]
    field_simp
  have hshift : HasSum (fun n : ℕ => r ^ (n + 1) / Nat.factorial (n + 1) * (((n + 1 : ℕ)) : ℝ))
      (r * Real.exp r) :=
    hbase.congr_fun (fun n => (hterm n).symm)
  have h0 : (r ^ 0 / Nat.factorial 0 * ((0 : ℕ) : ℝ)) = 0 := by simp
  have hsum := HasSum.zero_add (f := fun m : ℕ => r ^ m / Nat.factorial m * (m : ℝ)) hshift
  simpa [h0] using hsum

/-- Second moment of the exponential series. -/
private lemma hasSum_pow_div_factorial_sq (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / Nat.factorial n * (n : ℝ) ^ 2)
      ((r + r ^ 2) * Real.exp r) := by
  have hbase : HasSum (fun n : ℕ => r ^ 2 * (r ^ n / Nat.factorial n))
      (r ^ 2 * Real.exp r) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).mul_left (r ^ 2)
    simpa [Real.exp_eq_exp_ℝ] using h
  have hterm : ∀ n : ℕ, r ^ 2 * (r ^ n / Nat.factorial n)
      = r ^ (n + 2) / Nat.factorial (n + 2) * (((n + 2 : ℕ)) : ℝ)
        * ((((n + 2 : ℕ)) : ℝ) - 1) := by
    intro n
    have h1 : ((((n + 2 : ℕ))) : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      linarith
    have h1' : ((((n + 1 : ℕ))) : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      linarith
    have h2 : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfact : ((Nat.factorial (n + 2) : ℕ) : ℝ)
        = (((n + 2 : ℕ)) : ℝ) * (((n + 1 : ℕ)) : ℝ) * (Nat.factorial n : ℝ) := by
      have e1 : n + 2 = (n + 1) + 1 := by omega
      rw [e1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hpow : r ^ (n + 2) = r ^ 2 * r ^ n := by ring
    rw [hfact, hpow]
    field_simp
    push_cast
    ring
  have hshift2 : HasSum
      (fun n : ℕ => r ^ (n + 2) / Nat.factorial (n + 2) * (((n + 2 : ℕ)) : ℝ)
        * ((((n + 2 : ℕ)) : ℝ) - 1))
      (r ^ 2 * Real.exp r) :=
    hbase.congr_fun (fun n => (hterm n).symm)
  have hshift1 : HasSum
      (fun n : ℕ => r ^ ((n + 1) + 1) / Nat.factorial ((n + 1) + 1)
        * ((((n + 1) + 1 : ℕ)) : ℝ) * (((((n + 1) + 1 : ℕ)) : ℝ) - 1))
      (r ^ 2 * Real.exp r) := by
    have e : ∀ n : ℕ, (n + 1) + 1 = n + 2 := fun n => by omega
    simpa [e] using hshift2
  have h1v : HasSum
      (fun m : ℕ => r ^ (m + 1) / Nat.factorial (m + 1) * (((m + 1 : ℕ)) : ℝ)
        * ((((m + 1 : ℕ)) : ℝ) - 1))
      ((r ^ 1 / Nat.factorial 1 * (((1 : ℕ)) : ℝ) * ((((1 : ℕ)) : ℝ) - 1))
        + r ^ 2 * Real.exp r) :=
    HasSum.zero_add
      (f := fun m : ℕ => r ^ (m + 1) / Nat.factorial (m + 1) * (((m + 1 : ℕ)) : ℝ)
        * ((((m + 1 : ℕ)) : ℝ) - 1)) hshift1
  have h10 : (r ^ 1 / Nat.factorial 1 * (((1 : ℕ)) : ℝ) * ((((1 : ℕ)) : ℝ) - 1)) = 0 := by
    simp
  rw [h10, zero_add] at h1v
  have h0v : HasSum
      (fun m : ℕ => r ^ m / Nat.factorial m * (m : ℝ) * ((m : ℝ) - 1))
      ((r ^ 0 / Nat.factorial 0 * ((0 : ℕ) : ℝ) * ((((0 : ℕ)) : ℝ) - 1))
        + r ^ 2 * Real.exp r) :=
    HasSum.zero_add
      (f := fun m : ℕ => r ^ m / Nat.factorial m * (m : ℝ) * ((m : ℝ) - 1)) h1v
  have h00 : (r ^ 0 / Nat.factorial 0 * ((0 : ℕ) : ℝ) * ((((0 : ℕ)) : ℝ) - 1)) = 0 := by
    simp
  rw [h00, zero_add] at h0v
  have hdecomp : ∀ n : ℕ, r ^ n / Nat.factorial n * (n : ℝ) ^ 2
      = (r ^ n / Nat.factorial n * (n : ℝ) * ((n : ℝ) - 1))
        + (r ^ n / Nat.factorial n * (n : ℝ)) := by
    intro n
    ring
  have hadd := h0v.add (hasSum_pow_div_factorial_mul r)
  have hval : r ^ 2 * Real.exp r + r * Real.exp r = (r + r ^ 2) * Real.exp r := by ring
  rw [hval] at hadd
  exact hadd.congr_fun hdecomp

/-- Mean of the Poisson law. -/
private lemma integral_id_poissonMeasure (r : ℝ≥0) :
    ∫ n, ((n : ℕ) : ℝ) ∂(poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  have h := (hasSum_pow_div_factorial_mul (r : ℝ)).mul_left (Real.exp (-(r : ℝ)))
  have hval : Real.exp (-(r : ℝ)) * ((r : ℝ) * Real.exp (r : ℝ)) = (r : ℝ) := by
    have he : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp (-(r : ℝ)) * ((r : ℝ) * Real.exp (r : ℝ))
        = (r : ℝ) * (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) := by ring
      _ = (r : ℝ) := by rw [he, mul_one]
  rw [hval] at h
  have hterm : ∀ n : ℕ, Real.exp (-(r : ℝ)) * ((r : ℝ) ^ n / Nat.factorial n * (n : ℝ))
      = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / Nat.factorial n) • ((n : ℕ) : ℝ) := by
    intro n
    simp [smul_eq_mul]
    ring
  exact (h.congr_fun (fun n => (hterm n).symm)).tsum_eq

/-- Integrability of the identity against the Poisson law. -/
private lemma integrable_id_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => ((n : ℕ) : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := ((hasSum_pow_div_factorial_mul (r : ℝ)).mul_left
    (Real.exp (-(r : ℝ)))).summable
  refine (summable_congr (fun n => ?_)).mpr h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
  ring

/-- Second moment of the Poisson law. -/
private lemma integral_sq_poissonMeasure (r : ℝ≥0) :
    ∫ n, (((n : ℕ) : ℝ) ^ 2) ∂(poissonMeasure r) = (r : ℝ) + (r : ℝ) ^ 2 := by
  rw [integral_poissonMeasure]
  have h := (hasSum_pow_div_factorial_sq (r : ℝ)).mul_left (Real.exp (-(r : ℝ)))
  have hval : Real.exp (-(r : ℝ)) * (((r : ℝ) + (r : ℝ) ^ 2) * Real.exp (r : ℝ))
      = (r : ℝ) + (r : ℝ) ^ 2 := by
    have he : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp (-(r : ℝ)) * (((r : ℝ) + (r : ℝ) ^ 2) * Real.exp (r : ℝ))
        = ((r : ℝ) + (r : ℝ) ^ 2) * (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) := by ring
      _ = (r : ℝ) + (r : ℝ) ^ 2 := by rw [he, mul_one]
  rw [hval] at h
  have hterm : ∀ n : ℕ, Real.exp (-(r : ℝ)) * ((r : ℝ) ^ n / Nat.factorial n * (n : ℝ) ^ 2)
      = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / Nat.factorial n) • (((n : ℕ) : ℝ) ^ 2) := by
    intro n
    simp [smul_eq_mul]
    ring
  exact (h.congr_fun (fun n => (hterm n).symm)).tsum_eq

/-- Integrability of the square against the Poisson law. -/
private lemma integrable_sq_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (((n : ℕ) : ℝ) ^ 2)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := ((hasSum_pow_div_factorial_sq (r : ℝ)).mul_left
    (Real.exp (-(r : ℝ)))).summable
  refine (summable_congr (fun n => ?_)).mpr h
  rw [Real.norm_of_nonneg (sq_nonneg ((n : ℝ)))]
  ring

private lemma measurable_poissonRate (L M : ℝ) :
    Measurable (fun g : ℝ => poissonMeasure (Real.toNNReal (L * M * g))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hfn : (fun g : ℝ => poissonMeasure (Real.toNNReal (L * M * g)) s)
      = fun g => ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-(((Real.toNNReal (L * M * g)) : ℝ≥0) : ℝ))
          * (((Real.toNNReal (L * M * g)) : ℝ≥0) : ℝ) ^ n / (Nat.factorial n : ℝ))
        * s.indicator 1 n := by
    funext g
    rw [poissonMeasure, Measure.sum_apply _ hs]
    congr with n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [hfn]
  refine Measurable.tsum fun n => ?_
  refine Measurable.mul ?_ measurable_const
  refine Measurable.ennreal_ofReal ?_
  have hrate : Measurable
      (fun g : ℝ => (((Real.toNNReal (L * M * g)) : ℝ≥0) : ℝ)) := by
    refine NNReal.continuous_coe.measurable.comp ?_
    refine measurable_real_toNNReal.comp ?_
    exact measurable_const.mul measurable_id
  have hexp : Measurable
      (fun g : ℝ => Real.exp (-(((Real.toNNReal (L * M * g)) : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_neg.comp hrate)
  exact (hexp.mul (hrate.pow_const n)).div_const _

private noncomputable def poissonKernel (L M : ℝ) : Kernel ℝ ℕ :=
  ⟨fun g => poissonMeasure (Real.toNNReal (L * M * g)), measurable_poissonRate L M⟩

private lemma mixed_poisson_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℕ) (S : Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L M : ℝ)
    (hY : Measurable Y) (hS : Measurable S)
    (hSlaw : HasLaw S ν P)
    (hYcond : ⇑(condDistrib Y S P) =ᵐ[P.map S]
      fun g : ℝ => poissonMeasure (Real.toNNReal (L * M * g))) :
    HasLaw Y (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) P := by
  have h1 := condDistrib_comp_map (X := S) (Y := Y) (μ := P)
    hS.aemeasurable hY.aemeasurable
  have h2 := Measure.bind_congr_right hYcond
  refine ⟨hY.aemeasurable, ?_⟩
  rw [← h1, h2, hSlaw.map_eq]

private lemma integrable_cast_compPoisson
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L M : ℝ) (hc : 0 ≤ L * M)
    (hνnn : ∀ᵐ g ∂ν, 0 ≤ g)
    (hνint : Integrable id ν) :
    Integrable (fun k : ℕ => ((k : ℕ) : ℝ))
      (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) := by
  have hκ : (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g)))
      = poissonKernel L M ∘ₘ ν := rfl
  rw [hκ, Measure.integrable_comp_iff
    ((by fun_prop : Measurable (fun k : ℕ => ((k : ℕ) : ℝ))).aestronglyMeasurable)]
  constructor
  · exact ae_of_all _ fun g => integrable_id_poissonMeasure _
  · have hinner : ∀ g : ℝ, (∫ k : ℕ, ‖(((k : ℕ)) : ℝ)‖ ∂(poissonKernel L M g))
        = (((Real.toNNReal (L * M * g)) : ℝ≥0) : ℝ) := by
      intro g
      have hcongr : (fun k : ℕ => ‖(((k : ℕ)) : ℝ)‖)
          = fun k : ℕ => (((k : ℕ)) : ℝ) := by
        funext k
        exact Real.norm_of_nonneg (Nat.cast_nonneg k)
      rw [hcongr]
      exact integral_id_poissonMeasure _
    have hrate : ∀ᵐ g ∂ν, (∫ k : ℕ, ‖(((k : ℕ)) : ℝ)‖ ∂(poissonKernel L M g))
        = (L * M) * g := by
      filter_upwards [hνnn] with g hg
      rw [hinner g]
      have hnn : 0 ≤ L * M * g := mul_nonneg hc hg
      rw [Real.coe_toNNReal _ hnn]
    have hcm : Integrable (fun g : ℝ => (L * M) * g) ν := hνint.const_mul (L * M)
    have hrate' : (fun g : ℝ => ∫ k : ℕ, ‖(((k : ℕ)) : ℝ)‖ ∂(poissonKernel L M g))
        =ᵐ[ν] (fun g => (L * M) * g) := hrate
    exact hcm.congr hrate'.symm

private lemma integral_cast_compPoisson
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L M : ℝ) (hc : 0 ≤ L * M)
    (hνnn : ∀ᵐ g ∂ν, 0 ≤ g)
    (hint : Integrable (fun k : ℕ => ((k : ℕ) : ℝ))
      (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g)))) :
    (∫ k, ((k : ℕ) : ℝ) ∂(ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))))
      = (L * M) * (∫ g, g ∂ν) := by
  have hκ : (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g)))
      = poissonKernel L M ∘ₘ ν := rfl
  rw [hκ, Measure.comp_eq_comp_const_apply]
  have hint' : Integrable (fun k : ℕ => ((k : ℕ) : ℝ))
      ((poissonKernel L M ∘ₖ Kernel.const Unit ν) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, ← hκ]
  rw [Kernel.integral_comp hint', Kernel.const_apply]
  have hinner : (fun g : ℝ => ∫ k : ℕ, ((k : ℕ) : ℝ) ∂(poissonKernel L M g))
      =ᵐ[ν] (fun g => (L * M) * g) := by
    filter_upwards [hνnn] with g hg
    have hnn : 0 ≤ L * M * g := mul_nonneg hc hg
    have h := integral_id_poissonMeasure (Real.toNNReal (L * M * g))
    rwa [Real.coe_toNNReal _ hnn] at h
  rw [integral_congr_ae hinner, integral_const_mul]

private lemma memLp_cast_compPoisson
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L M : ℝ) (hc : 0 ≤ L * M)
    (hνnn : ∀ᵐ g ∂ν, 0 ≤ g)
    (hνint : Integrable id ν)
    (hνsq : Integrable (fun g : ℝ => g ^ 2) ν) :
    MemLp (fun k : ℕ => ((k : ℕ) : ℝ)) 2
      (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) := by
  rw [memLp_two_iff_integrable_sq
    ((by fun_prop : Measurable (fun k : ℕ => ((k : ℕ) : ℝ))).aestronglyMeasurable)]
  have hκ : (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g)))
      = poissonKernel L M ∘ₘ ν := rfl
  rw [hκ, Measure.integrable_comp_iff
    ((by fun_prop : Measurable
      (fun k : ℕ => (((k : ℕ)) : ℝ) ^ 2)).aestronglyMeasurable)]
  constructor
  · exact ae_of_all _ fun g => integrable_sq_poissonMeasure _
  · have hinner2 : ∀ g : ℝ, (∫ k : ℕ, ‖(((k : ℕ)) : ℝ) ^ 2‖ ∂(poissonKernel L M g))
        = (((Real.toNNReal (L * M * g)) : ℝ≥0) : ℝ)
          + ((((Real.toNNReal (L * M * g)) : ℝ≥0) : ℝ)) ^ 2 := by
      intro g
      have hcongr : (fun k : ℕ => ‖(((k : ℕ)) : ℝ) ^ 2‖)
          = fun k : ℕ => (((k : ℕ)) : ℝ) ^ 2 := by
        funext k
        exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hcongr]
      exact integral_sq_poissonMeasure _
    have houter : Integrable (fun g : ℝ => (L * M) * g + ((L * M) * g) ^ 2) ν := by
      have h1 : Integrable (fun g : ℝ => (L * M) * g) ν := hνint.const_mul _
      have h2 : Integrable (fun g : ℝ => ((L * M) * g) ^ 2) ν := by
        have h2' : Integrable (fun g : ℝ => (L * M) ^ 2 * g ^ 2) ν :=
          hνsq.const_mul _
        refine h2'.congr ?_
        exact ae_of_all _ fun g => by ring
      exact h1.add h2
    have hrate2 : (fun g : ℝ => ∫ k : ℕ, ‖(((k : ℕ)) : ℝ) ^ 2‖ ∂(poissonKernel L M g))
        =ᵐ[ν] (fun g => (L * M) * g + ((L * M) * g) ^ 2) := by
      filter_upwards [hνnn] with g hg
      rw [hinner2 g]
      have hnn : 0 ≤ L * M * g := mul_nonneg hc hg
      rw [Real.coe_toNNReal _ hnn]
    exact houter.congr hrate2.symm

private lemma integral_sq_compPoisson
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L M : ℝ) (hc : 0 ≤ L * M)
    (hνnn : ∀ᵐ g ∂ν, 0 ≤ g)
    (hνint : Integrable id ν)
    (hνsq : Integrable (fun g : ℝ => g ^ 2) ν)
    (hint2 : Integrable (fun k : ℕ => (((k : ℕ)) : ℝ) ^ 2)
      (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g)))) :
    (∫ k, (((k : ℕ)) : ℝ) ^ 2 ∂(ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))))
      = (L * M) * (∫ g, g ∂ν) + (L * M) ^ 2 * (∫ g, g ^ 2 ∂ν) := by
  have hκ : (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g)))
      = poissonKernel L M ∘ₘ ν := rfl
  rw [hκ, Measure.comp_eq_comp_const_apply]
  have hint2' : Integrable (fun k : ℕ => (((k : ℕ)) : ℝ) ^ 2)
      ((poissonKernel L M ∘ₖ Kernel.const Unit ν) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, ← hκ]
  rw [Kernel.integral_comp hint2', Kernel.const_apply]
  have hinner : (fun g : ℝ => ∫ k : ℕ, (((k : ℕ)) : ℝ) ^ 2 ∂(poissonKernel L M g))
      =ᵐ[ν] (fun g => (L * M) * g + ((L * M) * g) ^ 2) := by
    filter_upwards [hνnn] with g hg
    have hnn : 0 ≤ L * M * g := mul_nonneg hc hg
    have h := integral_sq_poissonMeasure (Real.toNNReal (L * M * g))
    rwa [Real.coe_toNNReal _ hnn] at h
  have h1 : Integrable (fun g : ℝ => (L * M) * g) ν := hνint.const_mul _
  have h2 : Integrable (fun g : ℝ => ((L * M) * g) ^ 2) ν := by
    have h2' : Integrable (fun g : ℝ => (L * M) ^ 2 * g ^ 2) ν := hνsq.const_mul _
    refine h2'.congr ?_
    exact ae_of_all _ fun g => by ring
  rw [integral_congr_ae hinner, integral_add h1 h2, integral_const_mul]
  congr 1
  have heq : (fun g : ℝ => ((L * M) * g) ^ 2)
      = fun g => (L * M) ^ 2 * g ^ 2 := by
    funext g
    ring
  rw [heq, integral_const_mul]

private lemma bind_poisson_zero
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L M : ℝ) (hc : 0 ≤ L * M)
    (hνnn : ∀ᵐ g ∂ν, 0 ≤ g) :
    (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))).real {k | k = 0}
      = ∫ g, Real.exp (-((L * M) * g)) ∂ν := by
  have hs : MeasurableSet ({k : ℕ | k = 0}) :=
    measurableSet_eq_fun measurable_id measurable_const
  have hbind : (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) {k | k = 0}
      = ∫⁻ g, (poissonKernel L M g) {k | k = 0} ∂ν :=
    Measure.bind_apply hs (poissonKernel L M).measurable.aemeasurable
  have hset : ({k : ℕ | k = 0}) = {(0 : ℕ)} := rfl
  have hpt : ∀ g : ℝ, (poissonKernel L M g) {k | k = 0}
      = ENNReal.ofReal
        (Real.exp (-((((Real.toNNReal (L * M * g)) : ℝ≥0) : ℝ)))) := by
    intro g
    have h := poissonMeasure_singleton (Real.toNNReal (L * M * g)) 0
    rw [hset]
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h
    exact h
  have hexp : Integrable (fun g : ℝ => Real.exp (-((L * M) * g))) ν :=
    Integrable.of_bound
      ((by fun_prop : Measurable
        (fun g : ℝ => Real.exp (-((L * M) * g)))).aestronglyMeasurable)
      1 (by
        filter_upwards [hνnn] with g hg
        rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        have hnn : 0 ≤ (L * M) * g := mul_nonneg hc hg
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn))
  have hnn_exp : 0 ≤ᵐ[ν] (fun g : ℝ => Real.exp (-((L * M) * g))) :=
    ae_of_all _ fun g => le_of_lt (Real.exp_pos _)
  have h0ae : (fun g : ℝ => (poissonKernel L M g) {k | k = 0})
      =ᵐ[ν] (fun g => ENNReal.ofReal (Real.exp (-((L * M) * g)))) := by
    filter_upwards [hνnn] with g hg
    rw [hpt g]
    have hnn : 0 ≤ L * M * g := mul_nonneg hc hg
    rw [Real.coe_toNNReal _ hnn]
  rw [measureReal_def, hbind, lintegral_congr_ae h0ae,
    ← ofReal_integral_eq_lintegral_ofReal hexp hnn_exp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_exp)]

private lemma mixed_poisson_core
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℕ) (S : Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L M : ℝ) (hc : 0 ≤ L * M)
    (hY : Measurable Y) (hS : Measurable S)
    (hνnn : ∀ᵐ g ∂ν, 0 ≤ g)
    (hSlaw : HasLaw S ν P)
    (hYcond : ⇑(condDistrib Y S P) =ᵐ[P.map S]
      fun g : ℝ => poissonMeasure (Real.toNNReal (L * M * g)))
    (hSint : Integrable S P)
    (hS2 : MemLp S 2 P) :
    HasLaw Y (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) P
    ∧ Integrable (fun ω => ((Y ω : ℕ) : ℝ)) P
    ∧ MemLp (fun ω => ((Y ω : ℕ) : ℝ)) 2 P
    ∧ (∫ ω, ((Y ω : ℕ) : ℝ) ∂P) = (L * M) * (∫ ω, S ω ∂P)
    ∧ variance (fun ω => ((Y ω : ℕ) : ℝ)) P
        = (L * M) * (∫ ω, S ω ∂P) + (L * M) ^ 2 * variance S P
    ∧ P.real {ω | Y ω = 0} = ∫ ω, Real.exp (-((L * M) * S ω)) ∂P := by
  have hYlaw := mixed_poisson_law P Y S ν L M hY hS hSlaw hYcond
  have hνint : Integrable id ν := by
    have h := (integrable_map_measure aestronglyMeasurable_id
      hS.aemeasurable).mpr hSint
    rwa [hSlaw.map_eq] at h
  have hSsq : Integrable (fun ω => (S ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).mp hS2
  have hνsq : Integrable (fun g : ℝ => g ^ 2) ν := by
    have h := (integrable_map_measure
      ((by fun_prop : Measurable (fun g : ℝ => g ^ 2)).aestronglyMeasurable)
      hS.aemeasurable).mpr hSsq
    rwa [hSlaw.map_eq] at h
  have hintμ := integrable_cast_compPoisson ν L M hc hνnn hνint
  have hmemμ := memLp_cast_compPoisson ν L M hc hνnn hνint hνsq
  have hint2μ : Integrable (fun k : ℕ => (((k : ℕ)) : ℝ) ^ 2)
      (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) :=
    (memLp_two_iff_integrable_sq
      ((by fun_prop : Measurable
        (fun k : ℕ => ((k : ℕ) : ℝ))).aestronglyMeasurable)).mp hmemμ
  have hmeanμ := integral_cast_compPoisson ν L M hc hνnn hintμ
  have h2ndμ := integral_sq_compPoisson ν L M hc hνnn hνint hνsq hint2μ
  have hYint : Integrable (fun ω => ((Y ω : ℕ) : ℝ)) P :=
    hYlaw.integrable_comp hintμ
  have hYmem : MemLp (fun ω => ((Y ω : ℕ) : ℝ)) 2 P :=
    hYlaw.memLp_comp hmemμ
  have hmeanP : (∫ ω, ((Y ω : ℕ) : ℝ) ∂P) = (L * M) * (∫ ω, S ω ∂P) := by
    have h1 : (∫ ω, ((Y ω : ℕ) : ℝ) ∂P)
        = ∫ k, ((k : ℕ) : ℝ)
          ∂(ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) :=
      hYlaw.integral_comp
        ((by fun_prop : Measurable
          (fun k : ℕ => ((k : ℕ) : ℝ))).aestronglyMeasurable)
    rw [h1, hmeanμ, ← hSlaw.integral_eq]
  have hvarP : variance (fun ω => ((Y ω : ℕ) : ℝ)) P
      = (L * M) * (∫ ω, S ω ∂P) + (L * M) ^ 2 * variance S P := by
    have hsqT : (∫ ω, ((((Y ω : ℕ)) : ℝ) ^ 2) ∂P)
        = ∫ k, ((((k : ℕ)) : ℝ) ^ 2)
          ∂(ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) :=
      hYlaw.integral_comp
        ((by fun_prop : Measurable
          (fun k : ℕ => (((k : ℕ)) : ℝ) ^ 2)).aestronglyMeasurable)
    have hsqS : (∫ g, g ^ 2 ∂ν) = ∫ ω, (S ω) ^ 2 ∂P :=
      (hSlaw.integral_comp
        ((by fun_prop : Measurable
          (fun g : ℝ => g ^ 2)).aestronglyMeasurable)).symm
    rw [variance_eq_sub hYmem, variance_eq_sub hS2]
    simp only [Pi.pow_apply]
    rw [hsqT, h2ndμ, hmeanP, hsqS, ← hSlaw.integral_eq]
    ring
  have hzeroP : P.real {ω | Y ω = 0}
      = ∫ ω, Real.exp (-((L * M) * S ω)) ∂P := by
    have hset : P.real {ω | Y ω = 0}
        = (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))).real
          {k | k = 0} :=
      hYlaw.measureReal_eq (measurableSet_eq_fun measurable_id measurable_const)
    have hexpT : (∫ g, Real.exp (-((L * M) * g)) ∂ν)
        = ∫ ω, Real.exp (-((L * M) * S ω)) ∂P :=
      (hSlaw.integral_comp
        ((by fun_prop : Measurable
          (fun g : ℝ => Real.exp (-((L * M) * g)))).aestronglyMeasurable)).symm
    rw [hset, bind_poisson_zero ν L M hc hνnn, hexpT]
  exact ⟨hYlaw, hYint, hYmem, hmeanP, hvarP, hzeroP⟩

private lemma gamma_zero_class
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (G : Ω → ℝ)
    (W : Measure ℝ) [IsProbabilityMeasure W]
    (L M : ℝ) (hc : 0 ≤ L * M)
    (m s : ℝ) (hm : 0 < m) (hs : 0 < s)
    (hW : W = gammaMeasure (m ^ 2 / s ^ 2) (m / s ^ 2))
    (hzero : P.real {ω | K ω = 0} = ∫ ω, Real.exp (-((L * M) * G ω)) ∂P)
    (hexpT : (∫ g, Real.exp (-((L * M) * g)) ∂W)
      = ∫ ω, Real.exp (-((L * M) * G ω)) ∂P) :
    P.real {ω | K ω = 0} = (1 + (L * M) * s ^ 2 / m) ^ (-(m ^ 2 / s ^ 2)) := by
  have ha : 0 < m ^ 2 / s ^ 2 := by positivity
  have hr : 0 < m / s ^ 2 := by positivity
  have ht : -(L * M) < m / s ^ 2 := lt_of_le_of_lt (neg_nonpos.mpr hc) hr
  have hmgf0 : (∫ g, Real.exp (-((L * M) * g)) ∂W) = mgf id W (-(L * M)) := by
    simp only [mgf, id_eq, neg_mul]
  rw [hzero, ← hexpT, hmgf0, hW, mgf_gammaMeasure_of_lt ha hr ht, sub_neg_eq_add]
  have h1 : m / s ^ 2 / (m / s ^ 2 + L * M)
      = ((m / s ^ 2 + L * M) / (m / s ^ 2))⁻¹ := by rw [inv_div]
  rw [h1, Real.inv_rpow (by positivity) _, ← Real.rpow_neg (by positivity) _]
  congr 1
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  field_simp

private lemma poisson_tail_mono
    (r₁ r₂ : ℝ≥0) (hle : r₁ ≤ r₂) (n : ℕ) :
    (poissonMeasure r₁) {k | n ≤ k} ≤ (poissonMeasure r₂) {k | n ≤ k} := by
  have hrw : r₂ = r₁ + (r₂ - r₁) := (add_tsub_cancel_of_le hle).symm
  have hXY : IndepFun (fun p : ℕ × ℕ => p.1) (fun p : ℕ × ℕ => p.2)
      ((poissonMeasure r₁).prod (poissonMeasure (r₂ - r₁))) :=
    indepFun_prod (X := id) (Y := id) (μ := poissonMeasure r₁)
      (ν := poissonMeasure (r₂ - r₁)) measurable_id measurable_id
  have hXlaw : HasLaw (fun p : ℕ × ℕ => p.1) (poissonMeasure r₁)
      ((poissonMeasure r₁).prod (poissonMeasure (r₂ - r₁))) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    have h := Measure.map_fst_prod (μ := poissonMeasure r₁)
      (ν := poissonMeasure (r₂ - r₁))
    rwa [measure_univ, one_smul] at h
  have hYlaw : HasLaw (fun p : ℕ × ℕ => p.2) (poissonMeasure (r₂ - r₁))
      ((poissonMeasure r₁).prod (poissonMeasure (r₂ - r₁))) := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    have h := Measure.map_snd_prod (μ := poissonMeasure r₁)
      (ν := poissonMeasure (r₂ - r₁))
    rwa [measure_univ, one_smul] at h
  have hsum := hXY.hasLaw_add_poissonMeasure hXlaw hYlaw
  rw [← hrw] at hsum
  have hsub : {p : ℕ × ℕ | n ≤ p.1} ⊆ {p : ℕ × ℕ | n ≤ p.1 + p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact le_trans hp (Nat.le_add_right _ _)
  have hle2 := measure_mono hsub
    (μ := (poissonMeasure r₁).prod (poissonMeasure (r₂ - r₁)))
  have hIci : MeasurableSet ({k : ℕ | n ≤ k}) :=
    measurableSet_le measurable_const measurable_id
  have hleft : ((poissonMeasure r₁).prod (poissonMeasure (r₂ - r₁)))
      {p : ℕ × ℕ | n ≤ p.1}
      = (poissonMeasure r₁) {k | n ≤ k} :=
    hXlaw.measure_eq hIci
  have hright : ((poissonMeasure r₁).prod (poissonMeasure (r₂ - r₁)))
      {p : ℕ × ℕ | n ≤ p.1 + p.2}
      = (poissonMeasure r₂) {k | n ≤ k} :=
    hsum.measure_eq hIci
  rw [hleft, hright] at hle2
  exact hle2

private lemma poissonKernel_prob (L M : ℝ) (g : ℝ) :
    IsProbabilityMeasure (poissonKernel L M g) := by
  have h : poissonKernel L M g
      = poissonMeasure (Real.toNNReal (L * M * g)) := rfl
  rw [h]
  exact inferInstance

private lemma tail_tower
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℕ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L M : ℝ)
    (hYlaw : HasLaw Y
      (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) P)
    (n : ℕ) :
    P.real {ω | n ≤ Y ω}
      = (∫⁻ g, (poissonKernel L M g) {k | n ≤ k} ∂ν).toReal := by
  have hIci : MeasurableSet ({k : ℕ | n ≤ k}) :=
    measurableSet_le measurable_const measurable_id
  have hset : P.real {ω | n ≤ Y ω}
      = (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))).real
        {k | n ≤ k} :=
    hYlaw.measureReal_eq hIci
  have hbind : (ν.bind fun g => poissonMeasure (Real.toNNReal (L * M * g)))
      {k | n ≤ k}
      = ∫⁻ g, (poissonKernel L M g) {k | n ≤ k} ∂ν :=
    Measure.bind_apply hIci (poissonKernel L M).measurable.aemeasurable
  rw [hset, measureReal_def, hbind]

private lemma mixed_poisson_compare
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (G : Ω → ℝ)
    (W : Measure ℝ) [IsProbabilityMeasure W]
    (L M : ℝ) (hc : 0 ≤ L * M)
    (hG : Measurable G)
    (hGlaw : HasLaw G W P)
    (hGnn : ∀ᵐ ω ∂P, 0 ≤ G ω)
    (hmeanK : (∫ ω, ((K ω : ℕ) : ℝ) ∂P) = (L * M) * (∫ ω, G ω ∂P))
    (hzeroK : P.real {ω | K ω = 0} = ∫ ω, Real.exp (-((L * M) * G ω)) ∂P)
    (hYlawK : HasLaw K
      (W.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))) P)
    (C : Ω → ℝ) (Kwh : Ω → ℕ)
    (hC : Measurable C) (hKwh : Measurable Kwh)
    (hCnn : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hSCint : Integrable (fun ω => G ω + C ω) P)
    (hSC2 : MemLp (fun ω => G ω + C ω) 2 P)
    (hKwhcond : ⇑(condDistrib Kwh (fun ω => G ω + C ω) P)
      =ᵐ[P.map (fun ω => G ω + C ω)]
      fun g : ℝ => poissonMeasure (Real.toNNReal ((L * M) * g)))
    (hGint : Integrable G P) :
    Integrable (fun ω => ((Kwh ω : ℕ) : ℝ)) P
    ∧ MemLp (fun ω => ((Kwh ω : ℕ) : ℝ)) 2 P
    ∧ (∫ ω, ((Kwh ω : ℕ) : ℝ) ∂P) = (L * M) * (∫ ω, (G ω + C ω) ∂P)
    ∧ variance (fun ω => ((Kwh ω : ℕ) : ℝ)) P
        = (L * M) * (∫ ω, (G ω + C ω) ∂P)
          + (L * M) ^ 2 * variance (fun ω => G ω + C ω) P
    ∧ (∫ ω, ((K ω : ℕ) : ℝ) ∂P) ≤ (∫ ω, ((Kwh ω : ℕ) : ℝ) ∂P)
    ∧ P.real {ω | Kwh ω = 0} ≤ P.real {ω | K ω = 0}
    ∧ ∀ n : ℕ, P.real {ω | n ≤ K ω} ≤ P.real {ω | n ≤ Kwh ω} := by
  have hSC : Measurable (fun ω => G ω + C ω) := hG.add hC
  have : IsProbabilityMeasure (P.map fun ω => G ω + C ω) :=
    (Measure.isProbabilityMeasure_map_iff hSC.aemeasurable).mpr inferInstance
  have hSnn : ∀ᵐ ω ∂P, 0 ≤ G ω + C ω := by
    filter_upwards [hGnn, hCnn] with ω hG hC
    exact add_nonneg hG hC
  have hνnn : ∀ᵐ g ∂(P.map fun ω => G ω + C ω), 0 ≤ g :=
    (ae_map_iff hSC.aemeasurable
      (measurableSet_le measurable_const measurable_id)).mpr hSnn
  have hSlaw : HasLaw (fun ω => G ω + C ω) (P.map fun ω => G ω + C ω) P :=
    hasLaw_map hSC.aemeasurable
  obtain ⟨hYlawWh, hYintWh, hYmemWh, hmeanWh, hvarWh, hzeroWh⟩ :=
    mixed_poisson_core P Kwh (fun ω => G ω + C ω)
      (P.map fun ω => G ω + C ω) L M hc hKwh hSC hνnn hSlaw hKwhcond
      hSCint hSC2
  have hmeanWh' : (∫ ω, ((Kwh ω : ℕ) : ℝ) ∂P)
      = (L * M) * (∫ ω, (G ω + C ω) ∂P) := hmeanWh
  have hzeroWh' : P.real {ω | Kwh ω = 0}
      = ∫ ω, Real.exp (-((L * M) * (G ω + C ω))) ∂P := hzeroWh
  have hCint : Integrable C P := by
    have h := hSCint.sub hGint
    refine h.congr ?_
    exact ae_of_all _ fun ω => add_sub_cancel_left _ _
  have hE : (∫ ω, (G ω + C ω) ∂P) = (∫ ω, G ω ∂P) + ∫ ω, C ω ∂P :=
    integral_add hGint hCint
  have hCmean : 0 ≤ ∫ ω, C ω ∂P := integral_nonneg_of_ae hCnn
  have hmean_le : (∫ ω, ((K ω : ℕ) : ℝ) ∂P)
      ≤ (∫ ω, ((Kwh ω : ℕ) : ℝ) ∂P) := by
    rw [hmeanK, hmeanWh', hE]
    have h := mul_nonneg hc hCmean
    have heq : (L * M) * ((∫ ω, G ω ∂P) + ∫ ω, C ω ∂P)
        = (L * M) * (∫ ω, G ω ∂P) + (L * M) * (∫ ω, C ω ∂P) :=
      mul_add _ _ _
    rw [heq]
    linarith
  have hexpG : Integrable (fun ω => Real.exp (-((L * M) * G ω))) P :=
    Integrable.of_bound
      ((by fun_prop : Measurable
        (fun ω => Real.exp (-((L * M) * G ω)))).aestronglyMeasurable)
      1 (by
        filter_upwards [hGnn] with ω hG
        rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        have hnn : 0 ≤ (L * M) * G ω := mul_nonneg hc hG
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn))
  have hexpSC : Integrable
      (fun ω => Real.exp (-((L * M) * (G ω + C ω)))) P :=
    Integrable.of_bound
      ((by fun_prop : Measurable
        (fun ω => Real.exp (-((L * M) * (G ω + C ω))))).aestronglyMeasurable)
      1 (by
        filter_upwards [hGnn, hCnn] with ω hG hC
        rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        have hnn : 0 ≤ (L * M) * (G ω + C ω) :=
          mul_nonneg hc (add_nonneg hG hC)
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn))
  have hzero_le : P.real {ω | Kwh ω = 0} ≤ P.real {ω | K ω = 0} := by
    rw [hzeroWh', hzeroK]
    refine integral_mono_ae hexpSC hexpG ?_
    filter_upwards [hGnn, hCnn] with ω hG hC
    apply Real.exp_le_exp.mpr
    have hle : (L * M) * G ω ≤ (L * M) * (G ω + C ω) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC) hc
    linarith
  have htail : ∀ n : ℕ, P.real {ω | n ≤ K ω} ≤ P.real {ω | n ≤ Kwh ω} := by
    intro n
    have hIci : MeasurableSet ({k : ℕ | n ≤ k}) :=
      measurableSet_le measurable_const measurable_id
    have hA := tail_tower P K W L M hYlawK n
    have hB := tail_tower P Kwh (P.map fun ω => G ω + C ω) L M hYlawWh n
    have hFmeasW : AEMeasurable
        (fun g : ℝ => (poissonKernel L M g) {k | n ≤ k}) W :=
      ((poissonKernel L M).measurable_coe hIci).aemeasurable
    have hFmeasS : AEMeasurable
        (fun g : ℝ => (poissonKernel L M g) {k | n ≤ k})
        (P.map fun ω => G ω + C ω) :=
      ((poissonKernel L M).measurable_coe hIci).aemeasurable
    have hFL : (∫⁻ g, (poissonKernel L M g) {k | n ≤ k} ∂W)
        = ∫⁻ ω, (poissonKernel L M (G ω)) {k | n ≤ k} ∂P :=
      (hGlaw.lintegral_comp hFmeasW).symm
    have hFR : (∫⁻ g, (poissonKernel L M g) {k | n ≤ k}
          ∂(P.map fun ω => G ω + C ω))
        = ∫⁻ ω, (poissonKernel L M ((fun ω => G ω + C ω) ω)) {k | n ≤ k} ∂P :=
      ((hasLaw_map hSC.aemeasurable).lintegral_comp hFmeasS).symm
    rw [hA, hB, hFL, hFR]
    refine ENNReal.toReal_mono ?_ (lintegral_mono_ae ?_)
    · refine lt_top_iff_ne_top.mp (lt_of_le_of_lt ?_ (by simp : (1 : ℝ≥0∞) < ∞))
      calc ∫⁻ ω, (poissonKernel L M ((fun ω => G ω + C ω) ω)) {k | n ≤ k} ∂P
          ≤ ∫⁻ ω, 1 ∂P := by
            refine lintegral_mono_ae (ae_of_all _ fun ω => ?_)
            have := poissonKernel_prob L M ((fun ω => G ω + C ω) ω)
            exact prob_le_one
        _ = 1 := by simp
    · filter_upwards [hGnn, hCnn] with ω hG hC
      have hle2 : Real.toNNReal ((L * M) * G ω)
          ≤ Real.toNNReal ((L * M) * (G ω + C ω)) :=
        Real.toNNReal_monotone
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC) hc)
      exact poisson_tail_mono _ _ hle2 n
  exact ⟨hYintWh, hYmemWh, hmeanWh, hvarWh, hmean_le, hzero_le, htail⟩

/-- **Transmission divergence as a mixed Poisson count.** Let `K` be the transmission divergence
of a transmission pair: the number of mutations separating the pathogen genomes sampled from
the infector and the infectee, counted as mutation events (infinite-sites model), not as a
Hamming distance over a finite alignment. Under a model with complete transmission bottleneck
and no within-host diversity, mutations accumulate between the infections of the two cases as a
Poisson process of daily rate `L * M`, with genome length `L` and per-site per-day mutation
rate `M`, while the infection-to-infection time `G` has the generation-time distribution `W`,
so `K | G ~ Poisson(L * M * G)`. Then `K` is a mixed Poisson count with

  `E K = L * M * E G`,
  `Var K = L * M * E G + (L * M)^2 * Var G`,
  `Pr{K = 0} = E e^{-L * M * G}`.

If `G` is gamma with mean `m` and standard deviation `s`, then
`Pr{K = 0} = (1 + L * M * s^2 / m)^{-m^2 / s^2}`.

With within-host diversity, the total within-host coalescent time `C` (summed over both hosts)
is added to the mixing distribution: `Kwh | (G + C) ~ Poisson(L * M * (G + C))`.
The resulting count has the same mean and variance formulas with `G + C` in place of `G`, a
mean at least `E K`, a probability of zero at most `Pr{K = 0}`, and a tail at least as heavy
(`Pr{K ≥ n} ≤ Pr{Kwh ≥ n}` for every `n`).

The conditional law is stated with `condDistrib`; the marginal Poisson mixture law
`transmissionDivergenceLaw W L M` is a derived conclusion. Generation times are nonnegative
almost surely and have finite first two moments (the source's mean `m` and standard deviation
`s`); the gamma case uses shape `m^2 / s^2` and rate `m / s^2`, whose Laplace transform is
supplied by `ProbabilityTheory.mgf_gammaMeasure_of_lt`.

Source: F. Campbell, C. Strang, N. Ferguson, A. Cori and T. Jombart, "When are pathogen
genome sequences informative of transmission events?", PLoS Pathogens 14 (2018), e1006885,
https://doi.org/10.1371/journal.ppat.1006885, for the model (Materials and methods,
"Estimating transmission divergence from simulated outbreaks": mutations accumulate between
the infections of a primary and a secondary case at a daily rate `L * M`, within-host
diversity is negligible and the bottleneck is complete) and for the observation that
transmission divergence "appears to follow a mixed Poisson distribution, with the mixing
distribution of the Poisson rate determined by variation in the generation-, sampling- and
coalescent times" (Results, "Transmission divergence"). The source does not print the
moment, zero-class, gamma or comparison formulas above; they follow from that model. -/
public theorem transmission_divergence_mixed_poisson
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (G : Ω → ℝ)
    (W : Measure ℝ) [IsProbabilityMeasure W]
    (L M : ℝ)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hK : Measurable K)
    (hG : Measurable G)
    (hW : ∀ᵐ g ∂W, 0 ≤ g)
    (hGlaw : HasLaw G W P)
    (hKcond : ⇑(condDistrib K G P) =ᵐ[P.map G]
      fun g : ℝ => poissonMeasure (Real.toNNReal (L * M * g)))
    (hGint : Integrable G P)
    (hG2 : MemLp G 2 P) :
    let c := L * M
    HasLaw K (transmissionDivergenceLaw W L M) P ∧
    Integrable (fun ω => (K ω : ℝ)) P ∧
    MemLp (fun ω => (K ω : ℝ)) 2 P ∧
    (∫ ω, (K ω : ℝ) ∂P) = c * (∫ ω, G ω ∂P) ∧
    variance (fun ω => (K ω : ℝ)) P =
      c * (∫ ω, G ω ∂P) + c ^ 2 * variance G P ∧
    P.real {ω | K ω = 0} = ∫ ω, Real.exp (-(c * G ω)) ∂P ∧
    (∀ m s : ℝ, 0 < m → 0 < s → W = gammaMeasure (m ^ 2 / s ^ 2) (m / s ^ 2) →
      P.real {ω | K ω = 0} = (1 + c * s ^ 2 / m) ^ (-(m ^ 2 / s ^ 2))) ∧
    ∀ (C : Ω → ℝ) (Kwh : Ω → ℕ),
      Measurable C → Measurable Kwh →
      (∀ᵐ ω ∂P, 0 ≤ C ω) →
      Integrable (fun ω => G ω + C ω) P →
      MemLp (fun ω => G ω + C ω) 2 P →
      (⇑(condDistrib Kwh (fun ω => G ω + C ω) P) =ᵐ[P.map (fun ω => G ω + C ω)]
        fun g : ℝ => poissonMeasure (Real.toNNReal (c * g))) →
      Integrable (fun ω => (Kwh ω : ℝ)) P ∧
      MemLp (fun ω => (Kwh ω : ℝ)) 2 P ∧
      (∫ ω, (Kwh ω : ℝ) ∂P) = c * (∫ ω, (G ω + C ω) ∂P) ∧
      variance (fun ω => (Kwh ω : ℝ)) P =
        c * (∫ ω, (G ω + C ω) ∂P) + c ^ 2 * variance (fun ω => G ω + C ω) P ∧
      (∫ ω, (K ω : ℝ) ∂P) ≤ (∫ ω, (Kwh ω : ℝ) ∂P) ∧
      P.real {ω | Kwh ω = 0} ≤ P.real {ω | K ω = 0} ∧
      ∀ n : ℕ, P.real {ω | n ≤ K ω} ≤ P.real {ω | n ≤ Kwh ω}
    := by
  have hc : 0 ≤ L * M := mul_nonneg hL hM
  have hGnn : ∀ᵐ ω ∂P, 0 ≤ G ω := by
    have hW' : ∀ᵐ g ∂(P.map G), 0 ≤ g := by rwa [hGlaw.map_eq]
    exact (ae_map_iff hG.aemeasurable
      (measurableSet_le measurable_const measurable_id)).mp hW'
  obtain ⟨hYlaw, hYint, hYmem, hmean, hvar, hzero⟩ :=
    mixed_poisson_core P K G W L M hc hK hG hW hGlaw hKcond hGint hG2
  have hexpT : (∫ g, Real.exp (-((L * M) * g)) ∂W)
      = ∫ ω, Real.exp (-((L * M) * G ω)) ∂P :=
    (hGlaw.integral_comp
      ((by fun_prop : Measurable
        (fun g : ℝ => Real.exp (-((L * M) * g)))).aestronglyMeasurable)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hYlaw
  · exact hYint
  · exact hYmem
  · exact hmean
  · exact hvar
  · exact hzero
  · intro m s hm hs hWg
    exact gamma_zero_class P K G W L M hc m s hm hs hWg hzero hexpT
  · intro C Kwh hC hKwh hCnn hSCint hSC2 hKwhcond
    exact mixed_poisson_compare P K G W L M hc hG hGlaw hGnn hmean hzero hYlaw
      C Kwh hC hKwh hCnn hSCint hSC2 hKwhcond hGint

end WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted
