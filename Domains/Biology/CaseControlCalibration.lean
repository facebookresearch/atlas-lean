/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Real
import MathlibExt.Probability.Statistics.Contiguity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic


/-! # Case–control shift and calibration of a Gaussian log-risk score

Proves exact Gaussian case-law shift and calibration for true and estimated log-risk scores:
the case law is the exponential tilt of the population law, tilting a Gaussian shifts its mean
by its variance, and the estimated score inherits a calibration factor, calibrated variance and
case–population AUC formulas.

Source: N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk
prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016),
392–406, Box 2, https://doi.org/10.1038/nrg.2016.27.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WantedExt.Biology.CaseControlCalibrationWanted

/-- The measure with density `exp (T - μ - v / 2)` with respect to `P`. When `P` is a probability
measure and `T` has law `N(μ, v)` under `P`, this density is `exp T / E_P[exp T]`, so the measure
is the exponential tilt of `P` by `T`. -/
noncomputable def caseLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → ℝ) (μ : ℝ) (v : ℝ≥0) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2)))

/-- AUC for independent draws from the case and population score laws, with half credit for ties.
The first coordinate is the case score; a larger score ranks as higher risk. -/
noncomputable def populationAUC {Ω : Type*} [MeasurableSpace Ω]
    (S : Ω → ℝ) (Q P : Measure Ω) : ℝ :=
  ((Q.map S).prod (P.map S)).real {z : ℝ × ℝ | z.2 < z.1} +
    (1 / 2 : ℝ) * ((Q.map S).prod (P.map S)).real {z : ℝ × ℝ | z.1 = z.2}

/-- The map of a tilted measure is the tilt of the map. -/
private theorem map_withDensity {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [SFinite μ] (f : Ω → α) (g : α → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ hs, withDensity_apply _ (hf hs),
    setLIntegral_map hs hg hf, Function.comp_def]

/-- Exponential tilt of a non-centered real Gaussian by `exp (x - μ - v / 2)` shifts the mean
by the variance. -/
private theorem gaussianReal_withDensity_exp_shift (μ : ℝ) (v : ℝ≥0) :
    (gaussianReal μ v).withDensity (fun x => ENNReal.ofReal (Real.exp (x - μ - (v : ℝ) / 2))) =
      gaussianReal (μ + (v : ℝ)) v := by
  have hmap : gaussianReal μ v = (gaussianReal 0 v).map (· + μ) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [hmap, ← map_withDensity _ _ _ (by measurability) (by fun_prop)]
  have htilt : (gaussianReal 0 v).withDensity
        ((fun x => ENNReal.ofReal (Real.exp (x - μ - (v : ℝ) / 2))) ∘ (· + μ)) =
        gaussianReal (1 * (v : ℝ)) v := by
    have hfun : ((fun x => ENNReal.ofReal (Real.exp (x - μ - (v : ℝ) / 2))) ∘ (· + μ)) =
        (fun y => ENNReal.ofReal (Real.exp (1 * y - 1 ^ 2 * (v : ℝ) / 2))) := by
      funext y
      simp only [Function.comp_apply]
      congr 1
      congr 1
      ring
    rw [hfun]
    exact MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp 1 v
  rw [htilt, gaussianReal_map_add_const, show (1 : ℝ) * (v : ℝ) + μ = μ + (v : ℝ) by ring]

/-- For a Gaussian-law variable, `exp X` is integrable with mean `exp (μ + v / 2)`. -/
private theorem integrable_exp_hasLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (μ : ℝ) (v : ℝ≥0) (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable (fun ω => Real.exp (X ω)) P ∧
      P[fun ω => Real.exp (X ω)] = Real.exp (μ + (v : ℝ) / 2) := by
  have h0 : Integrable (fun x => Real.exp (1 * x)) (gaussianReal μ v) :=
    integrable_exp_mul_gaussianReal 1
  have h1 := hX.integrable_comp (f := fun x => Real.exp (1 * x)) h0
  have heq : ((fun x => Real.exp (1 * x)) ∘ X) = (fun ω => Real.exp (X ω)) := by
    funext ω
    change Real.exp (1 * X ω) = Real.exp (X ω)
    rw [one_mul]
  rw [heq] at h1
  have hmean : P[fun ω => Real.exp (X ω)] = Real.exp (μ + (v : ℝ) / 2) := by
    have h2 : (fun ω => Real.exp (X ω)) = (fun ω => Real.exp (1 * X ω)) := by
      funext ω
      rw [one_mul]
    rw [h2]
    have h := mgf_gaussianReal hX 1
    rw [show mgf X P 1 = P[fun ω => Real.exp (1 * X ω)] from rfl] at h
    rw [show μ * 1 + (v : ℝ) * 1 ^ 2 / 2 = μ + (v : ℝ) / 2 by ring] at h
    exact h
  exact ⟨h1, hmean⟩

/-- The tilt density integrates to one when `exp X` has mean `exp b`. -/
private theorem lintegral_ofReal_exp_shift_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (b : ℝ)
    (hint : Integrable (fun ω => Real.exp (X ω)) P)
    (hmean : P[fun ω => Real.exp (X ω)] = Real.exp b) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω - b)) ∂P = 1 := by
  have heq : (fun ω => Real.exp (X ω - b)) =
      (fun ω => Real.exp (X ω) * Real.exp (-b)) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
  have hexp : Integrable (fun ω => Real.exp (X ω - b)) P := by
    rw [heq]
    exact hint.mul_const _
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω - b)) ∂P =
      ENNReal.ofReal (∫ ω, Real.exp (X ω - b) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hexp
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)).symm
  rw [h1, heq, integral_mul_const, hmean]
  have hb : Real.exp b * Real.exp (-b) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hb, ENNReal.ofReal_one]

/-- The case law is a probability measure. -/
private theorem isProbabilityMeasure_caseLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℝ) (μ : ℝ) (v : ℝ≥0)
    (hint : Integrable (fun ω => Real.exp (T ω)) P)
    (hmean : P[fun ω => Real.exp (T ω)] = Real.exp (μ + (v : ℝ) / 2)) :
    IsProbabilityMeasure
      (P.withDensity fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))) := by
  have hdens : (fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))) =
      (fun ω => ENNReal.ofReal (Real.exp (T ω - (μ + (v : ℝ) / 2)))) := by
    funext ω
    congr 1
    congr 1
    ring
  rw [hdens]
  refine ⟨?mass⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_ofReal_exp_shift_eq_one P T _ hint hmean

/-- The case law of an event as a normalized tilted integral. -/
private theorem caseLaw_real_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℝ) (μ : ℝ) (v : ℝ≥0)
    (hint : Integrable (fun ω => Real.exp (T ω)) P)
    (hmean : P[fun ω => Real.exp (T ω)] = Real.exp (μ + (v : ℝ) / 2))
    (A : Set Ω) (hA : MeasurableSet A) :
    (P.withDensity fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))).real A =
      (∫ ω in A, Real.exp (T ω) ∂P) / P[fun ω => Real.exp (T ω)] := by
  have heq : (fun ω => Real.exp (T ω - μ - (v : ℝ) / 2)) =
      (fun ω => Real.exp (T ω) * Real.exp (-(μ + (v : ℝ) / 2))) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp : IntegrableOn (fun ω => Real.exp (T ω - μ - (v : ℝ) / 2)) A P := by
    rw [heq]
    exact (hint.mul_const _).integrableOn
  have h1 : ∫⁻ ω in A, ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2)) ∂P =
      ENNReal.ofReal (∫ ω in A, Real.exp (T ω - μ - (v : ℝ) / 2) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hexp
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)).symm
  rw [withDensity_real_apply _ hA, h1, heq, integral_mul_const]
  have hpos : 0 ≤ (∫ ω in A, Real.exp (T ω) ∂P) * Real.exp (-(μ + (v : ℝ) / 2)) :=
    mul_nonneg (setIntegral_nonneg hA fun ω _ => (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal hpos, hmean, Real.exp_neg]
  exact (div_eq_mul_inv _ _).symm

/-- The true score under the case law is Gaussian with mean shifted by the variance. -/
private theorem hasLaw_caseLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℝ) (μ : ℝ) (v : ℝ≥0)
    (hT : Measurable T) (hTlaw : HasLaw T (gaussianReal μ v) P) :
    HasLaw T (gaussianReal (μ + (v : ℝ)) v)
      (P.withDensity fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))) := by
  have hmap : (P.withDensity fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))).map T =
      gaussianReal (μ + (v : ℝ)) v := by
    have h := map_withDensity P T
      (fun x => ENNReal.ofReal (Real.exp (x - μ - (v : ℝ) / 2))) hT (by fun_prop)
    have h1 : (P.withDensity fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))).map T =
        (P.map T).withDensity (fun x => ENNReal.ofReal (Real.exp (x - μ - (v : ℝ) / 2))) := h
    rw [h1, hTlaw.map_eq]
    exact gaussianReal_withDensity_exp_shift μ v
  exact ⟨hT.aemeasurable, hmap⟩

/-- The regression residual `T - a * E` is jointly Gaussian with `E` and independent of it
when `a * Var[E] = cov[E, T]`. -/
private theorem indepFun_residual {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E T : Ω → ℝ)
    (hjoint : HasGaussianLaw (fun ω => (E ω, T ω)) P) (a : ℝ)
    (ha : a * Var[E; P] = cov[E, T; P]) :
    IndepFun E (fun ω => T ω - a * E ω) P ∧
      HasGaussianLaw (fun ω => (E ω, T ω - a * E ω)) P := by
  have hE : HasGaussianLaw E P := hjoint.fst
  have hT : HasGaussianLaw T P := hjoint.snd
  have hEmem : MemLp E 2 P := hE.memLp_two
  have hTmem : MemLp T 2 P := hT.memLp_two
  have haEmem : MemLp (fun ω => a * E ω) 2 P := hEmem.const_mul a
  have hET : HasGaussianLaw (fun ω => (E ω, T ω - a * E ω)) P := by
    have hmap := hjoint.map
      (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ))
    apply hmap.congr
    filter_upwards with ω
    simp [ContinuousLinearMap.prod_apply]
  have hcov : cov[E, fun ω => T ω - a * E ω; P] = 0 := by
    rw [covariance_fun_sub_right hEmem hTmem haEmem, covariance_const_mul_right,
      covariance_self hE.aemeasurable, ← ha, sub_self]
  exact ⟨hET.indepFun_of_covariance_eq_zero hcov, hET⟩

/-- The case law of the estimated score has the stated log-linear density ratio. -/
private theorem map_E_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E T : Ω → ℝ) (μ : ℝ) (v : ℝ≥0)
    (hE : Measurable E) (hT : Measurable T)
    (hTlaw : HasLaw T (gaussianReal μ v) P)
    (hjoint : HasGaussianLaw (fun ω => (E ω, T ω)) P)
    (hsSq : Var[E; P] ≠ 0) :
    (P.withDensity fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))).map E =
      (P.map E).withDensity fun x => ENNReal.ofReal
        (Real.exp ((cov[E, T; P] / Var[E; P]) * (x - P[E]) -
          cov[E, T; P] ^ 2 / (2 * Var[E; P]))) := by
  set m : ℝ := P[E] with hm
  set sSq : ℝ := Var[E; P] with hsq
  set c : ℝ := cov[E, T; P] with hc
  set a : ℝ := c / sSq with hadef
  set R : Ω → ℝ := fun ω => T ω - a * E ω with hRdef
  set F : ℝ → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (Real.exp (a * (x - m) - c ^ 2 / (2 * sSq))) with hFdef
  set G : ℝ → ℝ≥0∞ :=
    fun y => ENNReal.ofReal (Real.exp (y - (μ - a * m) - ((v : ℝ) - c ^ 2 / sSq) / 2))
    with hGdef
  have hsSq' : sSq ≠ 0 := hsSq
  have ha : a * sSq = c := by
    rw [hadef]
    exact div_mul_cancel₀ _ hsSq'
  have hEG : HasGaussianLaw E P := hjoint.fst
  have hTG : HasGaussianLaw T P := hjoint.snd
  have hEmem : MemLp E 2 P := hEG.memLp_two
  have hTmem : MemLp T 2 P := hTG.memLp_two
  have hEint : Integrable E P := hEG.integrable
  have hTint : Integrable T P := hTG.integrable
  have haEint : Integrable (fun ω => a * E ω) P := hEint.const_mul a
  have haEmem : MemLp (fun ω => a * E ω) 2 P := hEmem.const_mul a
  have hTmean : P[T] = μ := by
    rw [hTlaw.integral_eq]
    exact integral_id_gaussianReal
  have hTvar : Var[T; P] = (v : ℝ) := by
    rw [hTlaw.variance_eq]
    exact variance_id_gaussianReal
  obtain ⟨hindep, hET⟩ := indepFun_residual P E T hjoint a ha
  have hR : HasGaussianLaw R P := hET.snd
  have hRmeas : Measurable R := by
    rw [hRdef]
    exact hT.sub (measurable_const.mul hE)
  have hRmean : P[R] = μ - a * m := by
    have h := integral_sub hTint haEint
    rw [integral_const_mul, hTmean] at h
    rw [hRdef, hm]
    exact h
  have hRvar : Var[R; P] = (v : ℝ) - c ^ 2 / sSq := by
    rw [hRdef, variance_fun_sub hTmem haEmem, hTvar, covariance_const_mul_right,
      covariance_comm, variance_const_mul, ← hc, ← hsq, hadef]
    field_simp [hsSq']
    ring
  have hRlaw : HasLaw R (gaussianReal (μ - a * m) ((v : ℝ) - c ^ 2 / sSq).toNNReal) P := by
    have hmap := hR.map_eq_gaussianReal
    rw [hRmean, hRvar] at hmap
    exact ⟨hR.aemeasurable, hmap⟩
  have hvDnn : 0 ≤ (v : ℝ) - c ^ 2 / sSq := by
    rw [← hRvar]
    exact variance_nonneg _ _
  obtain ⟨hexpD, hDmean0⟩ := integrable_exp_hasLaw P R (μ - a * m)
    ((v : ℝ) - c ^ 2 / sSq).toNNReal hRlaw
  have hDmean : P[fun ω => Real.exp (R ω)] =
    Real.exp ((μ - a * m) + ((v : ℝ) - c ^ 2 / sSq) / 2) := by
    rw [Real.coe_toNNReal _ hvDnn] at hDmean0
    exact hDmean0
  have hDmass : ∫⁻ ω, G (R ω) ∂P = 1 := by
    have hfun : (fun ω => G (R ω)) =
        (fun ω => ENNReal.ofReal
          (Real.exp (R ω - ((μ - a * m) + ((v : ℝ) - c ^ 2 / sSq) / 2)))) := by
      funext ω
      rw [hGdef]
      change ENNReal.ofReal (Real.exp (R ω - (μ - a * m) - ((v : ℝ) - c ^ 2 / sSq) / 2)) = _
      congr 1
      congr 1
      rw [sub_sub]
    rw [hfun]
    exact lintegral_ofReal_exp_shift_eq_one P R _ hexpD hDmean
  have hF : Measurable F := by
    rw [hFdef]
    fun_prop
  have hG : Measurable G := by
    rw [hGdef]
    fun_prop
  have hexp_id : ∀ ω, Real.exp (T ω - μ - (v : ℝ) / 2) =
      Real.exp (a * (E ω - m) - c ^ 2 / (2 * sSq)) *
        Real.exp (R ω - (μ - a * m) - ((v : ℝ) - c ^ 2 / sSq) / 2) := by
    intro ω
    rw [hRdef]
    change Real.exp (T ω - μ - (v : ℝ) / 2) =
      Real.exp (a * (E ω - m) - c ^ 2 / (2 * sSq)) *
        Real.exp ((T ω - a * E ω) - (μ - a * m) - ((v : ℝ) - c ^ 2 / sSq) / 2)
    rw [← Real.exp_add]
    congr 1
    field_simp [hsSq']
    ring
  have hsplit : (fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))) =
      (fun ω => F (E ω) * G (R ω)) := by
    funext ω
    have h := hexp_id ω
    rw [hFdef, hGdef]
    change ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2)) =
      ENNReal.ofReal (Real.exp (a * (E ω - m) - c ^ 2 / (2 * sSq))) *
        ENNReal.ofReal (Real.exp (R ω - (μ - a * m) - ((v : ℝ) - c ^ 2 / sSq) / 2))
    rw [h, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ext s hs
  rw [Measure.map_apply hE hs, withDensity_apply _ hs, withDensity_apply _ (hE hs), hsplit,
    ← lintegral_indicator (hE hs) _]
  have hfactor : ((E ⁻¹' s).indicator fun ω => F (E ω) * G (R ω)) =
      (fun ω => (s.indicator F) (E ω) * G (R ω)) := by
    funext ω
    by_cases hω : E ω ∈ s
    · simp only [Set.indicator_of_mem (Set.mem_preimage.mpr hω),
        Set.indicator_of_mem hω]
    · simp only [Set.indicator_of_notMem (fun h => hω (Set.mem_preimage.mp h)),
        Set.indicator_of_notMem hω, zero_mul]
  rw [hfactor]
  have hindep' : (fun ω => (s.indicator F) (E ω)) ⟂ᵢ[P] (fun ω => G (R ω)) :=
    hindep.comp (hF.indicator hs) hG
  have haE1 : AEMeasurable (fun ω => (s.indicator F) (E ω)) P :=
    ((hF.indicator hs).comp hE).aemeasurable
  have haE2 : AEMeasurable (fun ω => G (R ω)) P := (hG.comp hRmeas).aemeasurable
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' haE1 haE2 hindep',
    hDmass, mul_one, ← lintegral_indicator hs F, lintegral_map (hF.indicator hs) hE]

/-- The estimated score under the case law is Gaussian with mean shifted by the covariance. -/
private theorem hasLaw_E_caseLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E T : Ω → ℝ) (μ : ℝ) (v : ℝ≥0)
    (hE : Measurable E) (hT : Measurable T)
    (hTlaw : HasLaw T (gaussianReal μ v) P)
    (hjoint : HasGaussianLaw (fun ω => (E ω, T ω)) P)
    (hsSq : 0 < Var[E; P]) :
    HasLaw E (gaussianReal (P[E] + cov[E, T; P]) Var[E; P].toNNReal)
      (P.withDensity fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))) := by
  have hsSq' : Var[E; P] ≠ 0 := ne_of_gt hsSq
  have hmapE := map_E_withDensity P E T μ v hE hT hTlaw hjoint hsSq'
  have hEmap := hjoint.fst.map_eq_gaussianReal
  have hmap : (P.withDensity fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2))).map E =
      gaussianReal (P[E] + cov[E, T; P]) Var[E; P].toNNReal := by
    rw [hmapE, hEmap]
    have hshift : gaussianReal P[E] Var[E; P].toNNReal =
        (gaussianReal 0 Var[E; P].toNNReal).map (· + P[E]) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [hshift, ← map_withDensity _ _ _ (by measurability) (by fun_prop)]
    have htilt : (gaussianReal 0 Var[E; P].toNNReal).withDensity
          ((fun x => ENNReal.ofReal (Real.exp ((cov[E, T; P] / Var[E; P]) * (x - P[E]) -
            cov[E, T; P] ^ 2 / (2 * Var[E; P])))) ∘ (· + P[E])) =
          gaussianReal ((cov[E, T; P] / Var[E; P]) * (Var[E; P].toNNReal : ℝ))
            Var[E; P].toNNReal := by
      have hfun : ((fun x => ENNReal.ofReal (Real.exp ((cov[E, T; P] / Var[E; P]) * (x - P[E]) -
            cov[E, T; P] ^ 2 / (2 * Var[E; P])))) ∘ (· + P[E])) =
          (fun y => ENNReal.ofReal (Real.exp ((cov[E, T; P] / Var[E; P]) * y -
            (cov[E, T; P] / Var[E; P]) ^ 2 * (Var[E; P].toNNReal : ℝ) / 2))) := by
        funext y
        simp only [Function.comp_apply]
        congr 1
        congr 1
        have hsSq0 : ((Var[E; P].toNNReal : ℝ≥0) : ℝ) = Var[E; P] :=
          Real.coe_toNNReal _ hsSq.le
        rw [hsSq0]
        field_simp [hsSq']
        ring
      rw [hfun]
      exact MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp _ _
    rw [htilt, gaussianReal_map_add_const]
    have hcoe : ((Var[E; P].toNNReal : ℝ≥0) : ℝ) = Var[E; P] :=
      Real.coe_toNNReal _ hsSq.le
    have hmean : (cov[E, T; P] / Var[E; P]) * (Var[E; P].toNNReal : ℝ) + P[E] =
        P[E] + cov[E, T; P] := by
      rw [hcoe, div_mul_cancel₀ _ hsSq']
      exact add_comm _ _
    rw [hmean]
  exact ⟨hE.aemeasurable, hmap⟩

/-- The standard normal cdf is symmetric: `Φ(-x) = 1 - Φ(x)`. -/
private theorem cdf_neg_stdGaussian (x : ℝ) :
    cdf (gaussianReal 0 1) (-x) = 1 - cdf (gaussianReal 0 1) x := by
  have hnull : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal (by simp)
  have hneg : (gaussianReal (0 : ℝ) 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (fun x : ℝ => -x) ⁻¹' (Set.Iic (-x)) = Set.Ici x := by
    ext y
    simp
  have hIci : (gaussianReal (0 : ℝ) 1).real (Set.Iic (-x)) =
      (gaussianReal (0 : ℝ) 1).real (Set.Ici x) := by
    have h : ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ => -x)).real (Set.Iic (-x)) =
        (gaussianReal (0 : ℝ) 1).real ((fun x : ℝ => -x) ⁻¹' (Set.Iic (-x))) :=
      map_measureReal_apply measurable_neg measurableSet_Iic
    rw [hneg, hpre] at h
    exact h
  have hIio : (gaussianReal (0 : ℝ) 1).real (Set.Iic x) =
      (gaussianReal (0 : ℝ) 1).real (Set.Iio x) := by
    have hunion : Set.Iic x = Set.Iio x ∪ {x} := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq
    have hdisj : Disjoint (Set.Iio x) {x} := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      rw [Set.mem_singleton_iff] at hy2
      subst hy2
      exact absurd hy1 (lt_irrefl y)
    have h1 : (gaussianReal (0 : ℝ) 1) (Set.Iic x) = (gaussianReal (0 : ℝ) 1) (Set.Iio x) := by
      rw [hunion, measure_union hdisj (measurableSet_singleton x),
        hnull.measure_singleton x, add_zero]
    rw [measureReal_def, measureReal_def, h1]
  rw [cdf_eq_real, cdf_eq_real, hIci, hIio]
  have hcompl : Set.Ici x = (Set.Iio x)ᶜ := (Set.compl_Iio).symm
  rw [hcompl, measureReal_compl measurableSet_Iio, probReal_univ]

/-- The standard normal cdf at zero is one half. -/
private theorem cdf_zero_stdGaussian : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have h := cdf_neg_stdGaussian 0
  rw [neg_zero] at h
  linarith

/-- The standard normal cdf exceeds one half on positive arguments. -/
private theorem cdf_pos_stdGaussian (x : ℝ) (hx : 0 < x) :
    1 / 2 < cdf (gaussianReal 0 1) x := by
  have hsplit : (gaussianReal (0 : ℝ) 1).real (Set.Iic x) =
      (gaussianReal (0 : ℝ) 1).real (Set.Iic 0) + (gaussianReal (0 : ℝ) 1).real (Set.Ioc 0 x) := by
    have hunion : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h
        by_cases hy : y ≤ 0
        · exact Or.inl hy
        · exact Or.inr ⟨lt_of_not_ge hy, h⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact h.trans hx.le
        · exact h2
    have hdisj : Disjoint (Set.Iic 0) (Set.Ioc 0 x) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have hy1' : y ≤ 0 := hy1
      simp only [Set.mem_Ioc] at hy2
      exact absurd (hy1'.trans_lt hy2.1) (lt_irrefl y)
    have h1 : (gaussianReal (0 : ℝ) 1) (Set.Iic x) =
        (gaussianReal (0 : ℝ) 1) (Set.Iic 0) + (gaussianReal (0 : ℝ) 1) (Set.Ioc 0 x) := by
      rw [hunion, measure_union hdisj measurableSet_Ioc]
    rw [measureReal_def, measureReal_def, measureReal_def, h1,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hpos : 0 < (gaussianReal (0 : ℝ) 1).real (Set.Ioc 0 x) := by
    have hne : (gaussianReal (0 : ℝ) 1) (Set.Ioc 0 x) ≠ 0 := by
      intro h0
      have hvol := (gaussianReal_absolutelyContinuous' (0 : ℝ) (by simp)).null_mono
        (t := Set.Ioc 0 x) h0
      rw [Real.volume_Ioc] at hvol
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hx) hvol
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  rw [cdf_eq_real, hsplit, ← cdf_eq_real _ 0, cdf_zero_stdGaussian]
  linarith

/-- The standard normal cdf is below one half on negative arguments. -/
private theorem cdf_neg_lt_half (x : ℝ) (hx : x < 0) :
    cdf (gaussianReal 0 1) x < 1 / 2 := by
  have h := cdf_pos_stdGaussian (-x) (neg_pos.mpr hx)
  rw [cdf_neg_stdGaussian] at h
  linarith

/-- AUC between two Gaussian laws with common positive variance, via the standardized gap. -/
private theorem auc_gaussianGaussian {a b : ℝ} {τ : ℝ≥0} (hτ : τ ≠ 0) :
    ((gaussianReal a τ).prod (gaussianReal b τ)).real {z : ℝ × ℝ | z.2 < z.1} +
        (1 / 2 : ℝ) * ((gaussianReal a τ).prod (gaussianReal b τ)).real {z : ℝ × ℝ | z.1 = z.2} =
      cdf (gaussianReal 0 1) ((a - b) / Real.sqrt (2 * (τ : ℝ))) := by
  have hτpos : (0 : ℝ) < τ := by
    refine lt_of_le_of_ne' (NNReal.coe_nonneg τ) ?_
    intro hcon
    exact hτ (NNReal.coe_eq_zero.mp hcon)
  set σ : ℝ := Real.sqrt (2 * (τ : ℝ)) with hσ
  have hσpos : 0 < σ := by
    rw [hσ]
    exact Real.sqrt_pos.mpr (mul_pos two_pos hτpos)
  have h1 : HasLaw (fun z : ℝ × ℝ => z.1) (gaussianReal a τ)
      ((gaussianReal a τ).prod (gaussianReal b τ)) :=
    measurePreserving_fst.hasLaw
  have h2 : HasLaw (fun z : ℝ × ℝ => z.2) (gaussianReal b τ)
      ((gaussianReal a τ).prod (gaussianReal b τ)) :=
    measurePreserving_snd.hasLaw
  have hneg : HasLaw (fun z : ℝ × ℝ => -(z.2)) ((gaussianReal b τ).map (fun x => -x))
      ((gaussianReal a τ).prod (gaussianReal b τ)) :=
    (hasLaw_map (X := fun x : ℝ => -x) (by fun_prop)).fun_comp h2
  have hindep2 : IndepFun (fun z : ℝ × ℝ => z.1) (fun z : ℝ × ℝ => -(z.2))
      ((gaussianReal a τ).prod (gaussianReal b τ)) :=
    indepFun_prod₀ (X := id) (Y := fun x : ℝ => -x) aemeasurable_id
      measurable_neg.aemeasurable
  have hsub : HasLaw (fun z : ℝ × ℝ => z.1 - z.2) (gaussianReal (a - b) (τ + τ))
      ((gaussianReal a τ).prod (gaussianReal b τ)) := by
    have hconv : (gaussianReal a τ) ∗ ((gaussianReal b τ).map (fun x => -x)) =
        gaussianReal (a - b) (τ + τ) := by
      rw [gaussianReal_map_neg, gaussianReal_conv_gaussianReal, sub_eq_add_neg]
    have h := hindep2.hasLaw_add h1 hneg
    rw [hconv] at h
    apply h.congr
    filter_upwards with z
    simp [sub_eq_add_neg]
  have hmain : ((gaussianReal a τ).prod (gaussianReal b τ)).real {z : ℝ × ℝ | z.2 < z.1} =
      (gaussianReal (a - b) (τ + τ)).real (Set.Ioi 0) := by
    have hset : {z : ℝ × ℝ | z.2 < z.1} =
        (fun z : ℝ × ℝ => z.1 - z.2) ⁻¹' (Set.Ioi 0) := by
      ext z
      simp [sub_pos]
    have h := map_measureReal_apply (μ := (gaussianReal a τ).prod (gaussianReal b τ))
      (f := fun z : ℝ × ℝ => z.1 - z.2) (s := Set.Ioi 0)
      (measurable_fst.sub measurable_snd) measurableSet_Ioi
    rw [hsub.map_eq] at h
    rw [hset]
    exact h.symm
  have hstd : (gaussianReal (a - b) (τ + τ)).real (Set.Ioi 0) =
      cdf (gaussianReal 0 1) ((a - b) / σ) := by
    have hmap0 : (gaussianReal (a - b) (τ + τ)).map (fun x : ℝ => (x - (a - b)) / σ) =
        gaussianReal 0 1 := by
      have h1 := (gaussianReal_div_const
        (gaussianReal_sub_const (HasLaw.id (μ := gaussianReal (a - b) (τ + τ))) (a - b)) σ).map_eq
      have hmean : ((a - b) - (a - b)) / σ = 0 := by
        rw [sub_self, zero_div]
      have hvar : (τ + τ) / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 := by
        rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
        have hσ2 : σ ^ 2 = 2 * (τ : ℝ) := by
          rw [hσ]
          exact Real.sq_sqrt (le_of_lt (mul_pos two_pos hτpos))
        have hττ : ((τ + τ : ℝ≥0) : ℝ) = 2 * (τ : ℝ) := by
          push_cast
          ring
        have h2τ : (2 : ℝ) * (τ : ℝ) ≠ 0 := ne_of_gt (mul_pos two_pos hτpos)
        rw [hσ2, hττ, div_self h2τ]
      rw [hmean, hvar] at h1
      exact h1
    have hpre0 : Set.Ioi (0 : ℝ) =
        (fun x : ℝ => (x - (a - b)) / σ) ⁻¹' (Set.Ioi (-((a - b) / σ))) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage]
      rw [show -((a - b) / σ) = (-(a - b)) / σ from (neg_div _ _).symm]
      constructor
      · intro h
        rw [div_lt_iff₀ hσpos, div_mul_cancel₀ _ (ne_of_gt hσpos)]
        linarith
      · intro h
        rw [div_lt_iff₀ hσpos, div_mul_cancel₀ _ (ne_of_gt hσpos)] at h
        linarith
    have hIoi : (gaussianReal (a - b) (τ + τ)).real (Set.Ioi 0) =
        (gaussianReal 0 1).real (Set.Ioi (-((a - b) / σ))) := by
      have h := map_measureReal_apply (μ := gaussianReal (a - b) (τ + τ))
        (f := fun x : ℝ => (x - (a - b)) / σ) (s := Set.Ioi (-((a - b) / σ)))
        (by fun_prop) measurableSet_Ioi
      rw [hmap0, ← hpre0] at h
      exact h.symm
    have hIoi1 : (gaussianReal 0 1).real (Set.Ioi (-((a - b) / σ))) =
        1 - cdf (gaussianReal 0 1) (-((a - b) / σ)) := by
      have hcompl : Set.Ioi (-((a - b) / σ)) = (Set.Iic (-((a - b) / σ)))ᶜ :=
        (Set.compl_Iic).symm
      rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
    rw [hIoi, hIoi1, cdf_neg_stdGaussian]
    ring
  have hττ : τ + τ ≠ 0 := by
    intro hcon
    have h2 : ((τ + τ : ℝ≥0) : ℝ) = 2 * (τ : ℝ) := by
      push_cast
      ring
    rw [hcon] at h2
    simp only [NNReal.coe_zero] at h2
    linarith [mul_pos two_pos hτpos]
  have htie : ((gaussianReal a τ).prod (gaussianReal b τ)).real {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    have hnull : NullSingletonClass (gaussianReal (a - b) (τ + τ)) :=
      nullSingletonClass_gaussianReal hττ
    have hset : {z : ℝ × ℝ | z.1 = z.2} = (fun z : ℝ × ℝ => z.1 - z.2) ⁻¹' {0} := by
      ext z
      simp [sub_eq_zero]
    rw [hset]
    have h := map_measureReal_apply (μ := (gaussianReal a τ).prod (gaussianReal b τ))
      (f := fun z : ℝ × ℝ => z.1 - z.2) (s := ({0} : Set ℝ))
      (measurable_fst.sub measurable_snd) (measurableSet_singleton 0)
    rw [hsub.map_eq] at h
    have h0 : (gaussianReal (a - b) (τ + τ)).real {0} = 0 := by
      rw [measureReal_def, hnull.measure_singleton 0, ENNReal.toReal_zero]
    rw [h0] at h
    exact h.symm
  rw [hmain, htie, mul_zero, add_zero]
  exact hstd

/-- AUC between two Dirac masses at zero is one half (all mass on ties). -/
private theorem auc_dirac :
    ((gaussianReal 0 0).prod (gaussianReal 0 0)).real {z : ℝ × ℝ | z.2 < z.1} +
        (1 / 2 : ℝ) * ((gaussianReal 0 0).prod (gaussianReal 0 0)).real {z : ℝ × ℝ | z.1 = z.2} =
      1 / 2 := by
  rw [gaussianReal_zero_var, Measure.dirac_prod_dirac]
  have hlt : (Measure.dirac ((0 : ℝ), (0 : ℝ))).real {z : ℝ × ℝ | z.2 < z.1} = 0 := by
    rw [measureReal_def,
      Measure.dirac_apply' _ (measurableSet_lt measurable_snd measurable_fst)]
    have hmem : ((0 : ℝ), (0 : ℝ)) ∉ {z : ℝ × ℝ | z.2 < z.1} := by simp
    rw [Set.indicator_of_notMem hmem, ENNReal.toReal_zero]
  have heq : (Measure.dirac ((0 : ℝ), (0 : ℝ))).real {z : ℝ × ℝ | z.1 = z.2} = 1 := by
    rw [measureReal_def,
      Measure.dirac_apply' _ (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {z : ℝ × ℝ | z.1 = z.2} := by simp
    rw [Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
  rw [hlt, heq]
  ring

/-- Exact Gaussian case-law shift and calibration for true and estimated log-risk scores.
The true score has positive log-risk-scale variance `v`. The measurable scores `(E, T)` are
jointly Gaussian, and `E` has positive population variance. With `m = P[E]`, `s² = Var[E; P]`,
`c = cov[E, T; P]`, and `r = c / sqrt(s²)`, the case mean shifts by `v` for `T` and by `c` for
`E`. The estimated-score log density ratio has slope `c / s²`; multiplying `E` by that factor
produces variance and case mean shift `r²`. Here `r` is not the correlation coefficient.
The AUC formulas retain the orientation of `E` and count ties as one half, including the
constant calibrated score when `c = 0`. Measurability makes the event and score laws explicit.

The disease interpretation is approximate: a rare disease has risk approximately `exp T`,
and controls approximately follow the population law. This is not an exact Bernoulli model:
a nondegenerate Gaussian has positive probability of `T > 0`, where `exp T > 1`, however small
its mean. Risk and log-odds interpretations of the calibration factor inherit this approximation.
The discussion of adding signal or noise SNPs is qualitative and assumes no SNP-level model.
The centered Gaussian tilt prerequisite is
`MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp`.

Source: N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk
prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016),
392–406, Box 2, https://doi.org/10.1038/nrg.2016.27. -/
public theorem caseControl_shift_calibration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T E : Ω → ℝ) (μ : ℝ) (v : ℝ≥0)
    (hT : Measurable T) (hE : Measurable E)
    (hTlaw : HasLaw T (gaussianReal μ v) P) (hv : 0 < v)
    (hjoint : HasGaussianLaw (fun ω => (E ω, T ω)) P)
    (hEvar : 0 < Var[E; P]) :
    let Q := caseLaw P T μ v
    let m := P[E]
    let sSq := Var[E; P]
    let c := cov[E, T; P]
    let r := c / Real.sqrt sSq
    let a := c / sSq
    let K := fun ω => a * E ω
    let L := fun x : ℝ => Real.exp (a * (x - m) - c ^ 2 / (2 * sSq))
    Integrable (fun ω => Real.exp (T ω)) P ∧
    P[fun ω => Real.exp (T ω)] = Real.exp (μ + (v : ℝ) / 2) ∧
    IsProbabilityMeasure Q ∧
    (∀ A : Set Ω, MeasurableSet A →
      Q.real A = (∫ ω in A, Real.exp (T ω) ∂P) / P[fun ω => Real.exp (T ω)]) ∧
    (∀ ω, Real.exp (T ω - μ - (v : ℝ) / 2) =
      Real.exp (T ω) / P[fun ω => Real.exp (T ω)]) ∧
    HasLaw T (gaussianReal (μ + (v : ℝ)) v) Q ∧
    Var[T; P] = (v : ℝ) ∧
    populationAUC T Q P = cdf (gaussianReal 0 1) (Real.sqrt (v : ℝ) / Real.sqrt 2) ∧
    HasLaw E (gaussianReal m sSq.toNNReal) P ∧
    HasLaw E (gaussianReal (m + c) sSq.toNNReal) Q ∧
    Q.map E = (P.map E).withDensity (fun x => ENNReal.ofReal (L x)) ∧
    (∀ x, Real.log (L x) = a * (x - m) - c ^ 2 / (2 * sSq)) ∧
    HasLaw K (gaussianReal (a * m) (r ^ 2).toNNReal) P ∧
    HasLaw K (gaussianReal (a * m + r ^ 2) (r ^ 2).toNNReal) Q ∧
    Var[K; P] = r ^ 2 ∧ Var[K; Q] = r ^ 2 ∧ Q[K] - P[K] = r ^ 2 ∧
    populationAUC E Q P = cdf (gaussianReal 0 1) (r / Real.sqrt 2) ∧
    populationAUC K Q P = cdf (gaussianReal 0 1) (|r| / Real.sqrt 2) ∧
    (0 < c → populationAUC E Q P = populationAUC K Q P ∧
      (1 / 2 : ℝ) < populationAUC E Q P) ∧
    (c < 0 → populationAUC E Q P < (1 / 2 : ℝ) ∧
      populationAUC K Q P = 1 - populationAUC E Q P) ∧
    (c = 0 → (∀ ω, K ω = 0) ∧ Q.map E = P.map E ∧
      populationAUC E Q P = (1 / 2 : ℝ) ∧ populationAUC K Q P = (1 / 2 : ℝ))
    := by
  intro Q m sSq c r a K L
  have hEG : HasGaussianLaw E P := hjoint.fst
  have hEvar' : 0 < sSq := hEvar
  have hsSq0 : sSq ≠ 0 := ne_of_gt hEvar'
  have hsSqNN : sSq.toNNReal ≠ 0 := by
    intro hcon
    have h0 : (sSq.toNNReal : ℝ) = 0 := by
      rw [hcon]
      simp
    rw [Real.coe_toNNReal _ hEvar'.le] at h0
    linarith
  obtain ⟨hexpT, hZT⟩ := integrable_exp_hasLaw P T μ v hTlaw
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_caseLaw P T μ v hexpT hZT
  have hQreal : ∀ A : Set Ω, MeasurableSet A →
      Q.real A = (∫ ω in A, Real.exp (T ω) ∂P) / P[fun ω => Real.exp (T ω)] :=
    caseLaw_real_eq P T μ v hexpT hZT
  have hQpt : ∀ ω, Real.exp (T ω - μ - (v : ℝ) / 2) =
      Real.exp (T ω) / P[fun ω => Real.exp (T ω)] := by
    intro ω
    rw [hZT, show T ω - μ - (v : ℝ) / 2 = T ω - (μ + (v : ℝ) / 2) by ring, Real.exp_sub]
  have hTQ : HasLaw T (gaussianReal (μ + (v : ℝ)) v) Q := hasLaw_caseLaw P T μ v hT hTlaw
  have hTvar : Var[T; P] = (v : ℝ) := by
    rw [hTlaw.variance_eq]
    exact variance_id_gaussianReal
  have hEP : HasLaw E (gaussianReal m sSq.toNNReal) P :=
    ⟨hEG.aemeasurable, hEG.map_eq_gaussianReal⟩
  have hEQ : HasLaw E (gaussianReal (m + c) sSq.toNNReal) Q :=
    hasLaw_E_caseLaw P E T μ v hE hT hTlaw hjoint hEvar
  have hEmapQ : Q.map E = (P.map E).withDensity (fun x => ENNReal.ofReal (L x)) :=
    map_E_withDensity P E T μ v hE hT hTlaw hjoint hsSq0
  have hlog : ∀ x, Real.log (L x) = a * (x - m) - c ^ 2 / (2 * sSq) := by
    intro x
    change Real.log (Real.exp (a * (x - m) - c ^ 2 / (2 * sSq))) = _
    exact Real.log_exp _
  have hr2 : r ^ 2 = c ^ 2 / sSq := by
    change (c / Real.sqrt sSq) ^ 2 = c ^ 2 / sSq
    rw [div_pow, Real.sq_sqrt hEvar'.le]
  have hac : a * c = c ^ 2 / sSq := by
    change (c / sSq) * c = c ^ 2 / sSq
    rw [div_mul_eq_mul_div, pow_two c]
  have ha' : a * sSq = c := by
    change (c / sSq) * sSq = c
    exact div_mul_cancel₀ _ hsSq0
  have ha2 : a ^ 2 * sSq = c ^ 2 / sSq := by
    have e : a ^ 2 * sSq = a * (a * sSq) := by ring
    rw [e, ha', hac]
  have hV : NNReal.mk (a ^ 2) (sq_nonneg a) * sSq.toNNReal = (r ^ 2).toNNReal := by
    rw [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg r),
      Real.coe_toNNReal _ hEvar'.le]
    rw [hr2, ha2]
  have hmeanK : a * (m + c) = a * m + r ^ 2 := by
    rw [mul_add, hac, ← hr2]
  have hKP : HasLaw K (gaussianReal (a * m) (r ^ 2).toNNReal) P := by
    have h := gaussianReal_const_mul hEP a
    rw [hV] at h
    exact h
  have hKQ : HasLaw K (gaussianReal (a * m + r ^ 2) (r ^ 2).toNNReal) Q := by
    have h := gaussianReal_const_mul hEQ a
    rw [hV, hmeanK] at h
    exact h
  have hKvarP : Var[K; P] = r ^ 2 := by
    rw [hKP.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg r)]
  have hKvarQ : Var[K; Q] = r ^ 2 := by
    rw [hKQ.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg r)]
  have hKmean : Q[K] - P[K] = r ^ 2 := by
    have hQK : Q[K] = a * m + r ^ 2 := by
      rw [hKQ.integral_eq]
      exact integral_id_gaussianReal
    have hPK : P[K] = a * m := by
      rw [hKP.integral_eq]
      exact integral_id_gaussianReal
    rw [hQK, hPK]
    ring
  have hAUC_T : populationAUC T Q P =
      cdf (gaussianReal 0 1) (Real.sqrt (v : ℝ) / Real.sqrt 2) := by
    have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hAUC := auc_gaussianGaussian (a := μ + (v : ℝ)) (b := μ) (τ := v) (ne_of_gt hv)
    change ((Q.map T).prod (P.map T)).real {z : ℝ × ℝ | z.2 < z.1} + (1 / 2 : ℝ) *
      ((Q.map T).prod (P.map T)).real {z : ℝ × ℝ | z.1 = z.2} = _
    rw [hTQ.map_eq, hTlaw.map_eq, hAUC]
    congr 1
    rw [add_sub_cancel_left]
    have h2v : Real.sqrt (2 * (v : ℝ)) = Real.sqrt 2 * Real.sqrt (v : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    have hsv : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt hv0.le
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrtv : (0 : ℝ) < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv0
    rw [h2v, div_eq_div_iff (mul_ne_zero (ne_of_gt hsqrt2) (ne_of_gt hsqrtv)) (ne_of_gt hsqrt2)]
    linear_combination (-Real.sqrt 2) * hsv
  have hAUC_E : populationAUC E Q P = cdf (gaussianReal 0 1) (r / Real.sqrt 2) := by
    have hAUC := auc_gaussianGaussian (a := m + c) (b := m) (τ := sSq.toNNReal) hsSqNN
    change ((Q.map E).prod (P.map E)).real {z : ℝ × ℝ | z.2 < z.1} + (1 / 2 : ℝ) *
      ((Q.map E).prod (P.map E)).real {z : ℝ × ℝ | z.1 = z.2} = _
    rw [hEQ.map_eq, hEP.map_eq, hAUC]
    congr 1
    rw [add_sub_cancel_left, Real.coe_toNNReal _ hEvar'.le]
    change c / Real.sqrt (2 * sSq) = (c / Real.sqrt sSq) / Real.sqrt 2
    have h2s : Real.sqrt (2 * sSq) = Real.sqrt 2 * Real.sqrt sSq := Real.sqrt_mul (by norm_num) _
    rw [h2s, div_div]
    congr 1
    ring
  have hAUC_K : populationAUC K Q P = cdf (gaussianReal 0 1) (|r| / Real.sqrt 2) := by
    by_cases hc0 : c = 0
    · have ha0 : a = 0 := by
        change c / sSq = 0
        rw [hc0, zero_div]
      have hr0 : r = 0 := by
        change c / Real.sqrt sSq = 0
        rw [hc0, zero_div]
      have hmean0 : a * m + r ^ 2 = 0 := by
        rw [ha0, hr0]
        norm_num
      have ham0 : a * m = 0 := by
        rw [ha0, zero_mul]
      have hvar0 : (r ^ 2).toNNReal = 0 := by
        have h0 : (r : ℝ) ^ 2 = 0 := by
          rw [hr0]
          norm_num
        rw [h0, Real.toNNReal_zero]
      have hQK0 : Q.map K = gaussianReal 0 0 := by
        rw [hKQ.map_eq, hmean0, hvar0]
      have hPK0 : P.map K = gaussianReal 0 0 := by
        rw [hKP.map_eq, ham0, hvar0]
      have hrhs : |r| / Real.sqrt 2 = 0 := by
        rw [hr0]
        norm_num
      have hauc0 : populationAUC K Q P = 1 / 2 := by
        change ((Q.map K).prod (P.map K)).real {z : ℝ × ℝ | z.2 < z.1} + (1 / 2 : ℝ) *
          ((Q.map K).prod (P.map K)).real {z : ℝ × ℝ | z.1 = z.2} = _
        rw [hQK0, hPK0]
        exact auc_dirac
      rw [hauc0, hrhs]
      exact cdf_zero_stdGaussian.symm
    · have hr0 : r ≠ 0 := by
        change c / Real.sqrt sSq ≠ 0
        exact div_ne_zero hc0 (ne_of_gt (Real.sqrt_pos.mpr hEvar'))
      have hr20 : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      have hrNN : (r ^ 2).toNNReal ≠ 0 := by
        intro hcon
        have h0 : ((r ^ 2).toNNReal : ℝ) = 0 := by
          rw [hcon]
          simp
        rw [Real.coe_toNNReal _ (sq_nonneg r)] at h0
        exact hr0 (sq_eq_zero_iff.mp h0)
      have hAUC := auc_gaussianGaussian (a := a * m + r ^ 2) (b := a * m) (τ := (r ^ 2).toNNReal)
        hrNN
      change ((Q.map K).prod (P.map K)).real {z : ℝ × ℝ | z.2 < z.1} + (1 / 2 : ℝ) *
        ((Q.map K).prod (P.map K)).real {z : ℝ × ℝ | z.1 = z.2} = _
      rw [hKQ.map_eq, hKP.map_eq, hAUC]
      congr 1
      rw [add_sub_cancel_left, Real.coe_toNNReal _ (sq_nonneg r)]
      have habs : |r| ^ 2 = r ^ 2 := sq_abs r
      have h2r : Real.sqrt (2 * r ^ 2) = Real.sqrt 2 * |r| := by
        rw [show (2 : ℝ) * r ^ 2 = 2 * (|r| ^ 2) by rw [habs], Real.sqrt_mul (by norm_num),
          Real.sqrt_sq_eq_abs, abs_abs]
      have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [h2r, div_eq_div_iff (mul_ne_zero (ne_of_gt hsqrt2) (abs_ne_zero.mpr hr0))
        (ne_of_gt hsqrt2)]
      linear_combination (-Real.sqrt 2) * habs
  have hcase_pos : 0 < c → populationAUC E Q P = populationAUC K Q P ∧
      (1 / 2 : ℝ) < populationAUC E Q P := by
    intro hc
    have hrpos : 0 < r := by
      change 0 < c / Real.sqrt sSq
      exact div_pos hc (Real.sqrt_pos.mpr hEvar')
    refine ⟨?_, ?_⟩
    · rw [hAUC_E, hAUC_K, abs_of_pos hrpos]
    · rw [hAUC_E]
      exact cdf_pos_stdGaussian _ (div_pos hrpos (Real.sqrt_pos.mpr (by norm_num)))
  have hcase_neg : c < 0 → populationAUC E Q P < (1 / 2 : ℝ) ∧
      populationAUC K Q P = 1 - populationAUC E Q P := by
    intro hc
    have hrneg : r < 0 := by
      change c / Real.sqrt sSq < 0
      exact div_neg_of_neg_of_pos hc (Real.sqrt_pos.mpr hEvar')
    refine ⟨?_, ?_⟩
    · rw [hAUC_E]
      exact cdf_neg_lt_half _ (div_neg_of_neg_of_pos hrneg (Real.sqrt_pos.mpr (by norm_num)))
    · rw [hAUC_K, hAUC_E]
      have habs' : |r| / Real.sqrt 2 = -(r / Real.sqrt 2) := by
        rw [abs_of_neg hrneg, neg_div]
      rw [habs', cdf_neg_stdGaussian]
  have hcase_zero : c = 0 → (∀ ω, K ω = 0) ∧ Q.map E = P.map E ∧
      populationAUC E Q P = (1 / 2 : ℝ) ∧ populationAUC K Q P = (1 / 2 : ℝ) := by
    intro hc
    have ha0 : a = 0 := by
      change c / sSq = 0
      rw [hc, zero_div]
    have hr0 : r = 0 := by
      change c / Real.sqrt sSq = 0
      rw [hc, zero_div]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ω
      change a * E ω = 0
      rw [ha0, zero_mul]
    · have hL1 : (fun x => ENNReal.ofReal (L x)) = 1 := by
        funext x
        change ENNReal.ofReal (Real.exp (a * (x - m) - c ^ 2 / (2 * sSq))) = 1
        have hexp0 : a * (x - m) - c ^ 2 / (2 * sSq) = 0 := by
          rw [ha0, hc]
          norm_num
        rw [hexp0, Real.exp_zero, ENNReal.ofReal_one]
      rw [hEmapQ, hL1, withDensity_one]
    · rw [hAUC_E]
      have hrhs : r / Real.sqrt 2 = 0 := by
        rw [hr0, zero_div]
      rw [hrhs]
      exact cdf_zero_stdGaussian
    · rw [hAUC_K]
      have hrhs : |r| / Real.sqrt 2 = 0 := by
        rw [hr0]
        norm_num
      rw [hrhs]
      exact cdf_zero_stdGaussian
  exact ⟨hexpT, hZT, hQprob, hQreal, hQpt, hTQ, hTvar, hAUC_T, hEP, hEQ, hEmapQ, hlog, hKP, hKQ,
    hKvarP, hKvarQ, hKmean, hAUC_E, hAUC_K, hcase_pos, hcase_neg, hcase_zero⟩

end WantedExt.Biology.CaseControlCalibrationWanted
