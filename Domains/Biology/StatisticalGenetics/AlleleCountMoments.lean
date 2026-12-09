/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.ShetPosterior
public import Mathlib.Probability.Distributions.Gamma
public import MathlibExt.Probability.Statistics.RobbinsFormula
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import MathlibExt.Probability.Distributions.Gamma
import Domains.Biology.PopulationGenetics.Haldane
import MathlibExt.Probability.Distributions.GammaMoments


/-!
# Allele-count moments with mutation-rate inflation

`WantedExt.Biology.AlleleCountMomentsWanted.alleleCountRateLaw` mixes the
nonnegative Poisson rate obtained from the gamma approximation to allele frequency.

## Main results

`WantedExt.Biology.AlleleCountMomentsWanted.allele_count_moments_mutation_rate_inflation`
gives the baseline and inflated count means, variances, and finite second moments.

## References

V. Seplyarskiy et al., "Hotspots of human mutation point to clonal
expansions in spermatogonia", Nature (2025), Methods, equations (7)–(9),
https://doi.org/10.1038/s41586-025-09579-7.
-/

@[expose] public section

namespace WantedExt.Biology.AlleleCountMomentsWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.ShetPosterior
open scoped NNReal ENNReal

/-- Law of the Poisson rate `n X`: draw a mutation rate `u` from `g`, then draw
`X` with gamma shape `4 Ne κ u` and rate `4 Ne s`. At `u = 0`, use the
degenerate law at zero. The parameters used below have `Ne, s > 0` and `κ ≥ 1`;
the gamma law is supported on nonnegative reals, so `toNNReal` preserves `n X`. -/
noncomputable def alleleCountRateLaw (g : Measure ℝ≥0) (n : ℕ) (Ne s κ : ℝ) :
    Measure ℝ≥0 :=
  g.bind fun u =>
    (if u = 0 then Measure.dirac (0 : ℝ)
      else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)).map
      (fun x => Real.toNNReal ((n : ℝ) * x))

private lemma measurable_gamma_shape (A r : ℝ) (hA : 0 < A) :
    Measurable (fun u : ℝ≥0 => gammaMeasure (A * (u : ℝ)) r) := by
  have hΓ : Measurable (fun u : ℝ≥0 => Real.Gamma (A * (u : ℝ))) := by
    apply ContinuousOn.measurable_of_countable_compl (s := {0}ᶜ)
    · intro u hu
      have hu0 : 0 < (u : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr (by simpa using hu) : 0 < u)
      exact ((Real.hasDerivAt_Gamma_of_pos (mul_pos hA hu0)).continuousAt.comp
        (f := fun u : ℝ≥0 => A * (u : ℝ)) (by fun_prop)).continuousWithinAt
    · simp
  unfold gammaMeasure gammaPDF gammaPDFReal
  apply measurable_withDensity
  apply Measurable.ennreal_ofReal
  apply Measurable.ite
  · exact measurableSet_le measurable_const measurable_snd
  · have hG : Measurable (fun p : ℝ≥0 × ℝ => Real.Gamma (A * (p.1 : ℝ))) :=
      hΓ.comp measurable_fst
    fun_prop
  · exact measurable_const

private lemma measurable_frequency (Ne s κ : ℝ) (hNe : 0 < Ne) (hκ : 0 < κ) :
    Measurable (fun u : ℝ≥0 => if u = 0 then Measure.dirac (0 : ℝ)
      else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)) := by
  apply Measurable.ite (measurableSet_singleton 0)
  · exact measurable_const
  · simpa only [mul_assoc] using measurable_gamma_shape (4 * Ne * κ) (4 * Ne * s)
      (by positivity)

private lemma conditional_moments (n : ℕ) (Ne s κ : ℝ) (hNe : 0 < Ne)
    (hs : 0 < s) (hκ : 0 < κ) (u : ℝ≥0) :
    let Q := (if u = 0 then Measure.dirac (0 : ℝ)
      else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)).map
      (fun x => Real.toNNReal ((n : ℝ) * x))
    MemLp (fun v : ℝ≥0 => (v : ℝ)) 2 Q ∧
      (∫ v, (v : ℝ) ∂Q) = (n : ℝ) * κ * u / s ∧
      (∫ v, (v : ℝ) ^ 2 ∂Q) =
        ((n : ℝ) * κ / s) ^ 2 * (u : ℝ) ^ 2 +
          (n : ℝ) ^ 2 * κ / (4 * Ne * s ^ 2) * u := by
  dsimp only
  by_cases hu : u = 0
  · simp [hu]
  · have hu0 : 0 < (u : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hu : 0 < u)
    have ha : 0 < 4 * Ne * (κ * (u : ℝ)) := by positivity
    have hr : 0 < 4 * Ne * s := by positivity
    simp only [ite_eq_right hu]
    have heq : (fun x => (Real.toNNReal ((n : ℝ) * x) : ℝ)) =ᵐ[
        gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)] fun x => (n : ℝ) * x := by
      filter_upwards [ae_nonneg_gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)] with x hx
      exact Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) hx)
    have hlp : MemLp (fun x : ℝ => (n : ℝ) * x) 2
        (gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)) :=
      (memLp_id_gammaMeasure ha hr).const_mul (n : ℝ)
    refine ⟨(memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      ((memLp_congr_ae heq).2 hlp), ?_, ?_⟩
    · rw [integral_map (by fun_prop) (by fun_prop), integral_congr_ae heq,
        integral_const_mul, integral_id_gammaMeasure ha hr]
      field_simp
    · rw [integral_map (by fun_prop) (by fun_prop)]
      have heq2 := heq.fun_comp (fun x => x ^ 2)
      change (∫ x, ((fun x => x ^ 2) ∘ fun x => (Real.toNNReal ((n : ℝ) * x) : ℝ)) x
        ∂gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)) = _
      rw [integral_congr_ae heq2]
      simp only [Function.comp_apply]
      simp_rw [mul_pow]
      rw [integral_const_mul, integral_sq_gammaMeasure ha hr]
      field_simp

private lemma rate_probability (g : Measure ℝ≥0) [IsProbabilityMeasure g]
    (n : ℕ) (Ne s κ : ℝ) (hNe : 0 < Ne) (hs : 0 < s) (hκ : 0 < κ) :
    IsProbabilityMeasure (alleleCountRateLaw g n Ne s κ) := by
  let K : Kernel ℝ≥0 ℝ≥0 := ⟨fun u => (if u = 0 then Measure.dirac (0 : ℝ)
    else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)).map
    (fun x => Real.toNNReal ((n : ℝ) * x)), (Measure.measurable_map _ (by fun_prop)).comp
    (measurable_frequency Ne s κ hNe hκ)⟩
  change IsProbabilityMeasure (K ∘ₘ g)
  apply isProbabilityMeasure_bind K.measurable.aemeasurable
  apply ae_of_all
  intro u
  change IsProbabilityMeasure ((if u = 0 then Measure.dirac (0 : ℝ)
    else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)).map
    (fun x => Real.toNNReal ((n : ℝ) * x)))
  have hf : IsProbabilityMeasure (if u = 0 then Measure.dirac (0 : ℝ)
    else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)) := by
    by_cases hu : u = 0
    · simp only [ite_eq_left hu]
      infer_instance
    · simp only [ite_eq_right hu]
      apply isProbabilityMeasure_gammaMeasure
      · have hu0 : 0 < (u : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hu : 0 < u)
        positivity
      · positivity
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 hf

private lemma rate_square_integrable (g : Measure ℝ≥0) [IsProbabilityMeasure g]
    (hg : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 g)
    (n : ℕ) (Ne s κ : ℝ) (hNe : 0 < Ne) (hs : 0 < s) (hκ : 0 < κ) :
    Integrable (fun v : ℝ≥0 => (v : ℝ) ^ 2) (g.bind fun u => (if u = 0 then Measure.dirac (0 : ℝ)
      else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)).map
      (fun x => Real.toNNReal ((n : ℝ) * x))) := by
  let K : Kernel ℝ≥0 ℝ≥0 := ⟨fun u => (if u = 0 then Measure.dirac (0 : ℝ)
    else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)).map
    (fun x => Real.toNNReal ((n : ℝ) * x)), (Measure.measurable_map _ (by fun_prop)).comp
    (measurable_frequency Ne s κ hNe hκ)⟩
  have hc := conditional_moments n Ne s κ hNe hs hκ
  have hgi : Integrable (fun u : ℝ≥0 => (u : ℝ)) g := hg.integrable (by norm_num)
  have hg2 : Integrable (fun u : ℝ≥0 => (u : ℝ) ^ 2) g :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 hg
  have hs2 : Integrable (fun v : ℝ≥0 => (v : ℝ) ^ 2) (K ∘ₘ g) := by
    apply (Measure.integrable_comp_iff (by fun_prop)).2
    constructor
    · exact ae_of_all _ fun u => (memLp_two_iff_integrable_sq (by fun_prop)).1 (hc u).1
    · have hn : (fun u => ∫ v, ‖(v : ℝ) ^ 2‖ ∂K u) =
          (fun u : ℝ≥0 => ((n : ℝ) * κ / s) ^ 2 * (u : ℝ) ^ 2 +
            (n : ℝ) ^ 2 * κ / (4 * Ne * s ^ 2) * u) := by
        funext u
        simp only [Real.norm_eq_abs, abs_sq]
        exact (hc u).2.2
      rw [hn]
      exact (hg2.const_mul _).add (hgi.const_mul _)
  exact hs2

private lemma rate_moments (g : Measure ℝ≥0) [IsProbabilityMeasure g]
    (hg : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 g)
    (n : ℕ) (Ne s κ : ℝ) (hNe : 0 < Ne) (hs : 0 < s) (hκ : 0 < κ) :
    let R := alleleCountRateLaw g n Ne s κ
    MemLp (fun v : ℝ≥0 => (v : ℝ)) 2 R ∧
      (∫ v, (v : ℝ) ∂R) = (n : ℝ) * κ / s * (∫ u, (u : ℝ) ∂g) ∧
      (∫ v, (v : ℝ) ^ 2 ∂R) =
        ((n : ℝ) * κ / s) ^ 2 * (∫ u, (u : ℝ) ^ 2 ∂g) +
          (n : ℝ) ^ 2 * κ / (4 * Ne * s ^ 2) * (∫ u, (u : ℝ) ∂g) := by
  let K : Kernel ℝ≥0 ℝ≥0 := ⟨fun u => (if u = 0 then Measure.dirac (0 : ℝ)
    else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)).map
    (fun x => Real.toNNReal ((n : ℝ) * x)), (Measure.measurable_map _ (by fun_prop)).comp
    (measurable_frequency Ne s κ hNe hκ)⟩
  have hc := conditional_moments n Ne s κ hNe hs hκ
  have hgi : Integrable (fun u : ℝ≥0 => (u : ℝ)) g := hg.integrable (by norm_num)
  have hg2 : Integrable (fun u : ℝ≥0 => (u : ℝ) ^ 2) g :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 hg
  have hs2 := rate_square_integrable g hg n Ne s κ hNe hs hκ
  have hp : IsProbabilityMeasure (K ∘ₘ g) := rate_probability g n Ne s κ hNe hs hκ
  have hlp : MemLp (fun v : ℝ≥0 => (v : ℝ)) 2 (K ∘ₘ g) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hs2
  have hi : Integrable (fun v : ℝ≥0 => (v : ℝ)) (K ∘ₘ g) := hlp.integrable (by norm_num)
  refine ⟨hlp, ?_, ?_⟩
  · change (∫ v, (v : ℝ) ∂(K ∘ₘ g)) = _
    rw [Measure.comp_eq_comp_const_apply] at hi ⊢
    rw [Kernel.integral_comp (κ := Kernel.const Unit g) (η := K) (a := ()) hi]
    change (∫ u, ∫ v, (v : ℝ) ∂K u ∂g) = _
    have he : (fun u => ∫ v, (v : ℝ) ∂K u) =
        (fun u : ℝ≥0 => (n : ℝ) * κ / s * u) := by
      funext u
      exact (hc u).2.1.trans (by ring)
    change (∫ u, (fun u => ∫ v, (v : ℝ) ∂K u) u ∂g) = _
    rw [he, integral_const_mul]
  · change (∫ v, (v : ℝ) ^ 2 ∂(K ∘ₘ g)) = _
    change Integrable (fun v : ℝ≥0 => (v : ℝ) ^ 2) (K ∘ₘ g) at hs2
    rw [Measure.comp_eq_comp_const_apply] at hs2 ⊢
    rw [Kernel.integral_comp (κ := Kernel.const Unit g) (η := K) (a := ()) hs2]
    change (∫ u, ∫ v, (v : ℝ) ^ 2 ∂K u ∂g) = _
    have he : (fun u => ∫ v, (v : ℝ) ^ 2 ∂K u) =
        (fun u : ℝ≥0 => ((n : ℝ) * κ / s) ^ 2 * (u : ℝ) ^ 2 +
          (n : ℝ) ^ 2 * κ / (4 * Ne * s ^ 2) * u) := by
      funext u
      exact (hc u).2.2
    change (∫ u, (fun u => ∫ v, (v : ℝ) ^ 2 ∂K u) u ∂g) = _
    rw [he]
    rw [integral_add (hg2.const_mul _) (hgi.const_mul _), integral_const_mul,
      integral_const_mul]

private lemma poisson_integral (r : ℝ≥0) :
    (∫ k : ℕ, (k : ℝ) ∂poissonMeasure r) = r := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun k => Nat.cast_nonneg k) (by fun_prop)]
  simp only [ENNReal.ofReal_natCast]
  change (MathlibExt.Probability.GaltonWatson.mean (poissonMeasure r)).toReal = _
  rw [MathlibExt.Biology.PopulationGenetics.Haldane.mean_poissonMeasure]
  simp

private lemma poisson_integrable (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun k => Nat.cast_nonneg k)]
  simp only [ENNReal.ofReal_natCast]
  change MathlibExt.Probability.GaltonWatson.mean (poissonMeasure r) < ⊤
  rw [MathlibExt.Biology.PopulationGenetics.Haldane.mean_poissonMeasure]
  simp

private lemma poisson_measurable : Measurable poissonMeasure := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [poissonMeasure, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  fun_prop

private lemma poisson_second_sum (r : ℝ≥0) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * (poissonMeasure r).real {k})
      ((r : ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Nat.cast_one, zero_mul, sub_self, mul_zero, add_zero, sub_zero]
  convert (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2) using 1
  · funext k
    rw [poissonMeasure_real_singleton]
    simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      pow_succ]
    field_simp
    ring
  · simp

private lemma poisson_square (r : ℝ≥0) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 (poissonMeasure r) ∧
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure r) = (r : ℝ) ^ 2 + r := by
  have hfirst := hasSum_integral_poissonMeasure (poisson_integrable r)
  rw [poisson_integral] at hfirst
  have hsum : HasSum (fun k : ℕ => (poissonMeasure r).real {k} * (k : ℝ) ^ 2)
      ((r : ℝ) ^ 2 + r) := by
    convert (poisson_second_sum r).add hfirst using 1
    funext k
    simp only [smul_eq_mul, poissonMeasure_real_singleton]
    ring
  have h2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) (poissonMeasure r) := by
    apply integrable_poissonMeasure_iff.mpr
    simpa only [Real.norm_eq_abs, abs_sq, poissonMeasure_real_singleton] using hsum.summable
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).2 h2, ?_⟩
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul, poissonMeasure_real_singleton] using hsum.tsum_eq

private lemma poisson_mixture_eq (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (P : Measure ℕ) [IsProbabilityMeasure P]
    (hP : ∀ k, P.real {k} = poissonMixtureMass G k) :
    P = G.bind poissonMeasure := by
  let K : Kernel ℝ≥0 ℕ := ⟨poissonMeasure, poisson_measurable⟩
  have hp : IsProbabilityMeasure (K ∘ₘ G) :=
    isProbabilityMeasure_bind K.measurable.aemeasurable
      (ae_of_all _ fun r => (inferInstance : IsProbabilityMeasure (poissonMeasure r)))
  have hm (k : ℕ) : Measurable (fun r => (poissonMeasure r).real {k}) :=
    ((Measure.measurable_coe (measurableSet_singleton k)).comp poisson_measurable).ennreal_toReal
  have he (k : ℕ) : (K ∘ₘ G).real {k} = poissonMixtureMass G k := by
    rw [poissonMixtureMass, measureReal_def,
      Measure.bind_apply (measurableSet_singleton k) K.measurable.aemeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg)
        (hm k).aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro r
    exact (ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure r) {k})).symm
  apply Measure.ext_of_singleton
  intro k
  change P {k} = (K ∘ₘ G) {k}
  rw [← ENNReal.ofReal_toReal (measure_ne_top P {k}),
    ← ENNReal.ofReal_toReal (measure_ne_top (K ∘ₘ G) {k})]
  exact congrArg ENNReal.ofReal ((hP k).trans (he k).symm)

private lemma poisson_mixture_moments (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hG : MemLp (fun r : ℝ≥0 => (r : ℝ)) 2 G)
    (P : Measure ℕ) [IsProbabilityMeasure P]
    (hP : ∀ k, P.real {k} = poissonMixtureMass G k) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 P ∧
      (∫ k, (k : ℝ) ∂P) = (∫ r, (r : ℝ) ∂G) ∧
      variance (fun k : ℕ => (k : ℝ)) P =
        (∫ r, (r : ℝ) ∂G) + variance (fun r : ℝ≥0 => (r : ℝ)) G := by
  let K : Kernel ℝ≥0 ℕ := ⟨poissonMeasure, poisson_measurable⟩
  have hgi : Integrable (fun r : ℝ≥0 => (r : ℝ)) G := hG.integrable (by norm_num)
  have hg2 : Integrable (fun r : ℝ≥0 => (r : ℝ) ^ 2) G :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 hG
  have he : P = K ∘ₘ G := poisson_mixture_eq G P hP
  have h2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) P := by
    rw [he]
    apply (Measure.integrable_comp_iff (by fun_prop)).2
    constructor
    · exact ae_of_all _ fun r => (memLp_two_iff_integrable_sq (by fun_prop)).1 (poisson_square r).1
    · have hn : (fun r => ∫ k, ‖(k : ℝ) ^ 2‖ ∂K r) =
          (fun r : ℝ≥0 => (r : ℝ) ^ 2 + r) := by
        funext r
        simp only [Real.norm_eq_abs, abs_sq]
        exact (poisson_square r).2
      rw [hn]
      exact hg2.add hgi
  have hlp : MemLp (fun k : ℕ => (k : ℝ)) 2 P :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 h2
  have hi := hlp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmean : (∫ k, (k : ℝ) ∂P) = (∫ r, (r : ℝ) ∂G) := by
    rw [he, Measure.comp_eq_comp_const_apply] at hi ⊢
    rw [Kernel.integral_comp (κ := Kernel.const Unit G) (η := K) (a := ()) hi]
    change (∫ r, ∫ k, (k : ℝ) ∂poissonMeasure r ∂G) = _
    simp_rw [poisson_integral]
  have hsecond : (∫ k, (k : ℝ) ^ 2 ∂P) =
      (∫ r, (r : ℝ) ^ 2 ∂G) + (∫ r, (r : ℝ) ∂G) := by
    rw [he, Measure.comp_eq_comp_const_apply] at h2 ⊢
    rw [Kernel.integral_comp (κ := Kernel.const Unit G) (η := K) (a := ()) h2]
    change (∫ r, ∫ k, (k : ℝ) ^ 2 ∂poissonMeasure r ∂G) = _
    simp_rw [(poisson_square _).2]
    rw [integral_add hg2 hgi]
  refine ⟨hlp, hmean, ?_⟩
  rw [variance_eq_sub hlp, variance_eq_sub hG]
  change (∫ k, (k : ℝ) ^ 2 ∂P) - (∫ k, (k : ℝ) ∂P) ^ 2 = _
  rw [hsecond, hmean]
  simp only [Pi.pow_apply]
  ring

private lemma rate_variance (g : Measure ℝ≥0) [IsProbabilityMeasure g]
    (hg : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 g)
    (n : ℕ) (Ne s κ : ℝ) (hNe : 0 < Ne) (hs : 0 < s) (hκ : 0 < κ) :
    variance (fun r : ℝ≥0 => (r : ℝ)) (alleleCountRateLaw g n Ne s κ) =
      (n : ℝ) ^ 2 * κ / (4 * Ne * s ^ 2) * (∫ u, (u : ℝ) ∂g) +
        ((n : ℝ) * κ / s) ^ 2 * variance (fun u : ℝ≥0 => (u : ℝ)) g := by
  have hp : IsProbabilityMeasure (alleleCountRateLaw g n Ne s κ) :=
    rate_probability g n Ne s κ hNe hs hκ
  have hr := rate_moments g hg n Ne s κ hNe hs hκ
  rw [variance_eq_sub hr.1, variance_eq_sub hg]
  simp only [Pi.pow_apply]
  rw [hr.2.2, hr.2.1]
  ring

/-- Allele-count moments under the gamma approximation to mutation–selection–drift
balance, with fixed effective population size `Ne > 0`, selection coefficient
`s > 0`, and `n` sampled chromosomes. The nonnegative mutation rate has probability
law `g` and finite second moment (`hg`). Given a rate `u`, the allele frequency has
gamma shape `4 Ne u` and scale `1 / (4 Ne s)`; Mathlib's second gamma parameter is
the rate `4 Ne s`. Zero mutation rates use the degenerate law at zero, the
zero-shape limit. The approximation does not truncate frequencies at one.

The probability count laws `P` and `Pκ` have the Poisson-mixture masses specified
by `hP` and `hPκ`, encoding `K | X ~ Poisson(n X)`. Both counts have finite second
moments. The baseline mean is `n E[u] / s`, and its variance is the sum of sampling,
segregation, and mutation-rate heterogeneity terms. Replacing `u` by `κ u`, for
`κ ≥ 1`, multiplies the mean and the first two variance terms by `κ`, and the
heterogeneity term by `κ²`. Inflation changes the gamma shape, keeping its rate
fixed. The mean identity gives the rate-model comparison for an expansion factor.

Source: V. Seplyarskiy et al., "Hotspots of human mutation point to clonal
expansions in spermatogonia", Nature (2025), Methods, equations (7)–(9),
https://doi.org/10.1038/s41586-025-09579-7. -/
public theorem allele_count_moments_mutation_rate_inflation
    (g : Measure ℝ≥0) [IsProbabilityMeasure g]
    (hg : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 g)
    (n : ℕ) (Ne s κ : ℝ) (hNe : 0 < Ne) (hs : 0 < s) (hκ : 1 ≤ κ)
    (P Pκ : Measure ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Pκ]
    (hP : ∀ k, P.real {k} = poissonMixtureMass (alleleCountRateLaw g n Ne s 1) k)
    (hPκ : ∀ k, Pκ.real {k} = poissonMixtureMass (alleleCountRateLaw g n Ne s κ) k) :
    (MemLp (fun k : ℕ => (k : ℝ)) 2 P ∧
      (∫ k, (k : ℝ) ∂P) = balanceMean n (∫ u, (u : ℝ) ∂g) s ∧
      variance (fun k : ℕ => (k : ℝ)) P =
        balanceMean n (∫ u, (u : ℝ) ∂g) s +
        balanceMean n (∫ u, (u : ℝ) ∂g) s * (n / (4 * Ne * s)) +
        (n : ℝ) ^ 2 / s ^ 2 * variance (fun u : ℝ≥0 => (u : ℝ)) g) ∧
    (MemLp (fun k : ℕ => (k : ℝ)) 2 Pκ ∧
      (∫ k, (k : ℝ) ∂Pκ) = κ * balanceMean n (∫ u, (u : ℝ) ∂g) s ∧
      variance (fun k : ℕ => (k : ℝ)) Pκ =
        κ * balanceMean n (∫ u, (u : ℝ) ∂g) s * (1 + n / (4 * Ne * s)) +
        κ ^ 2 * ((n : ℝ) ^ 2 / s ^ 2) * variance (fun u : ℝ≥0 => (u : ℝ)) g)
    := by
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hp1 : IsProbabilityMeasure (alleleCountRateLaw g n Ne s 1) :=
    rate_probability g n Ne s 1 hNe hs zero_lt_one
  have hpκ : IsProbabilityMeasure (alleleCountRateLaw g n Ne s κ) :=
    rate_probability g n Ne s κ hNe hs hκ0
  have hr1 := rate_moments g hg n Ne s 1 hNe hs zero_lt_one
  have hrκ := rate_moments g hg n Ne s κ hNe hs hκ0
  have hc1 := poisson_mixture_moments (alleleCountRateLaw g n Ne s 1) hr1.1 P hP
  have hcκ := poisson_mixture_moments (alleleCountRateLaw g n Ne s κ) hrκ.1 Pκ hPκ
  constructor
  · refine ⟨hc1.1, ?_, ?_⟩
    · rw [hc1.2.1, hr1.2.1]
      unfold balanceMean
      ring
    · rw [hc1.2.2, rate_variance g hg n Ne s 1 hNe hs zero_lt_one, hr1.2.1]
      unfold balanceMean
      field_simp; ring
  · refine ⟨hcκ.1, ?_, ?_⟩
    · rw [hcκ.2.1, hrκ.2.1]
      unfold balanceMean
      ring
    · rw [hcκ.2.2, rate_variance g hg n Ne s κ hNe hs hκ0, hrκ.2.1]
      unfold balanceMean
      field_simp; ring

end WantedExt.Biology.AlleleCountMomentsWanted
