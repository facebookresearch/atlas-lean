/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Distributions.Uniform
import MathlibExt.Probability.SampleEmpiricalMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import MathlibExt.Probability.Statistics.EmpiricalMallows
import MathlibExt.Probability.Statistics.MallowsMetric
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence

/-!
# The bootstrap mean with separate data and resample sizes

Bickel and Freedman, “Some asymptotic theory for the bootstrap”, *Ann. Statist.* 9 (1981),
Theorem 2.1(a). Mallows' contraction compares the two centered sum laws uniformly in the
resample size. The classical central limit theorem applies to the population sum.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.Probability.Statistics.MallowsMetric

namespace MathlibExt.Probability.Statistics.BootstrapWanted

private noncomputable def normalized (μ : ProbabilityMeasure ℝ) (m : ℕ) : ProbabilityMeasure ℝ :=
  (convPow (μ.map (· - ∫ x, x ∂(μ : Measure ℝ))) m).map ((Real.sqrt m)⁻¹ • ·)

private lemma charFun_convPow (μ : ProbabilityMeasure ℝ) (m : ℕ) (t : ℝ) :
    charFun (convPow μ m : Measure ℝ) t = charFun (μ : Measure ℝ) t ^ m := by
  induction m with
  | zero => simp [convPow, charFun_dirac]
  | succ m ih => rw [convPow, toMeasure_conv, charFun_conv, ih, pow_succ]

private lemma normalized_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (μ : ProbabilityMeasure ℝ) (Y : Fin m → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P) (hl : ∀ i, P.map (Y i) = (μ : Measure ℝ)) :
    (normalized μ m : Measure ℝ) = P.map (fun ω =>
      (Real.sqrt m)⁻¹ * ∑ i, (Y i ω - ∫ x, x ∂(μ : Measure ℝ))) := by
  let c := ∫ x, x ∂(μ : Measure ℝ)
  let Z (i : Fin m) (ω : Ω) := Y i ω - c
  have hmZ (i) : Measurable (Z i) := (hm i).sub_const c
  have hiZ : iIndepFun Z P := hi.comp (fun _ y => y - c) (fun _ => measurable_id.sub_const c)
  have hlZ (i) : P.map (Z i) = (μ.map (· - c) : Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map, ← hl i,
      Measure.map_map (show Measurable (fun x : ℝ => x - c) by fun_prop) (hm i)]
    rfl
  have hsum : (convPow (μ.map (· - c)) m : Measure ℝ) = P.map (fun ω => ∑ i, Z i ω) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_convPow, hiZ.charFun_map_fun_sum_eq_prod (fun i => (hmZ i).aemeasurable)]
    simp [hlZ]
  change ((convPow (μ.map (· - c)) m : Measure ℝ).map _) = _
  rw [hsum, Measure.map_map (measurable_const_smul _)
    (Finset.measurable_fun_sum _ fun i _ => hmZ i)]
  rfl

private lemma normalized_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (hL : MemLp (X 0) 2 P)
    {v : ℝ≥0} (hv : variance (X 0) P = v) (μ : ProbabilityMeasure ℝ)
    (hμ : P.map (X 0) = (μ : Measure ℝ)) :
    Tendsto (normalized μ) atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) := by
  have hY : HasLaw id (gaussianReal 0 (variance (X 0) P).toNNReal) (gaussianReal 0 v) := by
    simp [hv]
  have h := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL hi hd).tendsto
  simp only [Measure.map_id] at h
  apply h.congr
  intro m
  apply Subtype.ext
  change P.map _ = (normalized μ m : Measure ℝ)
  rw [normalized_eq_map μ (fun i : Fin m => X i) (fun i => hm i)
    (hi.precomp Fin.val_injective) (fun i => (hd i).map_eq.trans hμ)]
  congr 1
  funext ω
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => X i ω) m,
    ← hμ, integral_map (f := fun x : ℝ => x) (hm 0).aemeasurable aestronglyMeasurable_id]
  simp

/-- The two coordinates play different roles: the Wasserstein bound depends only on the data
size, while the population central limit theorem depends only on the resample size. -/
private lemma joint_limit (F : ℕ → ProbabilityMeasure ℝ) (μ G : ProbabilityMeasure ℝ)
    (hF : ∀ n, MemLp id 2 (F n : Measure ℝ)) (hμ : MemLp id 2 (μ : Measure ℝ))
    (hw : Tendsto (fun n => wasserstein 2 (F n) μ) atTop (𝓝 0))
    (hc : Tendsto (normalized μ) atTop (𝓝 G)) :
    Tendsto (fun nm : ℕ × ℕ => normalized (F nm.1) nm.2) (atTop ×ˢ atTop) (𝓝 G) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.2
  rintro f hbd ⟨L, hL⟩
  let g : ℝ →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, hbd⟩
  have hpop := (tendsto_iff_forall_lipschitz_integral_tendsto.1 hc f hbd ⟨L, hL⟩).comp
    (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ atTop) atTop)
  apply hpop.congr_dist
  have hbound (nm : ℕ × ℕ) :
      edist (∫ x, f x ∂(normalized μ nm.2 : Measure ℝ))
          (∫ x, f x ∂(normalized (F nm.1) nm.2 : Measure ℝ)) ≤
        L * wasserstein 2 (F nm.1) μ := by
    rw [edist_comm, eDist_eq_eNorm_sub]
    refine (enorm_integral_sub_le_mul_wasserstein_one hL (g.integrable _) (g.integrable _)).trans ?_
    refine mul_le_mul_right ?_ _
    exact (wasserstein_mono one_pos one_le_two _ _).trans
      (wasserstein_two_normalizedSum_le _ _ (hF nm.1) hμ nm.2)
  have hlim : Tendsto (fun nm : ℕ × ℕ => (L : ℝ≥0∞) * wasserstein 2 (F nm.1) μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hw.comp tendsto_fst) (Or.inr ENNReal.coe_ne_top)
  have hd := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hbound
  simpa [Function.comp_def, ← dist_edist] using (ENNReal.tendsto_toReal (by simp)).comp hd

open MathlibExt.Probability.SampleEmpiricalMeasure

private noncomputable abbrev empirical (x : ℕ → ℝ) (n : ℕ) := sampleEmpiricalMeasure x (n + 1)

/-- Drawing a uniform index, rather than a uniform distinct value, retains multiplicities. -/
private lemma map_uniform_index (x : ℕ → ℝ) (n : ℕ) :
    (uniformOn (Set.univ : Set (Fin (n + 1)))).map (fun i : Fin (n + 1) => x i) =
      (empirical x n : Measure ℝ) := by
  classical
  have hu : uniformOn (Set.univ : Set (Fin (n + 1))) = Measure.uniformOfFinset Finset.univ := by
    apply Measure.ext_of_singleton
    intro i
    simp [uniformOn_univ]
  rw [hu, Measure.uniformOfFinset, Measure.map_finset_sum (measurable_of_finite _).aemeasurable]
  rw [toMeasure_sampleEmpiricalMeasure x (Nat.succ_ne_zero n),
    ← Fin.sum_univ_eq_sum_range (fun i => Measure.dirac (x i)), Finset.smul_sum]
  simp [Measure.map_smul _ (measurable_of_finite _).aemeasurable, Measure.map_dirac]

private lemma integral_normalized_empirical (x : ℕ → ℝ) (n m : ℕ) (f : ℝ →ᵇ ℝ) :
    (∫ y, f y ∂(normalized (empirical x n) m : Measure ℝ)) =
      (((n + 1 : ℕ) : ℝ) ^ m)⁻¹ * ∑ I : Fin m → Fin (n + 1),
        f (Real.sqrt m * ((m : ℝ)⁻¹ * ∑ j, x (I j) -
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), x i)) := by
  let U := uniformOn (Set.univ : Set (Fin (n + 1)))
  let Q := Measure.pi (fun _ : Fin m => U)
  let Y (j : Fin m) (I : Fin m → Fin (n + 1)) := x (I j)
  have hi : iIndepFun Y Q := iIndepFun_pi (X := fun _ (i : Fin (n + 1)) => x i)
    (fun _ => (measurable_of_finite _).aemeasurable)
  have hl (j) : Q.map (Y j) = (empirical x n : Measure ℝ) := by
    have he := (measurePreserving_eval (fun _ : Fin m => U) j).map_eq
    convert (map_uniform_index x n) using 1
    exact (Measure.map_map (measurable_of_finite (fun i : Fin (n + 1) => x i))
      (measurable_pi_apply j)).symm.trans (congrArg (Measure.map _) he)
  rw [normalized_eq_map _ Y (fun _ => measurable_of_finite _) hi hl,
    integral_map (measurable_of_finite _).aemeasurable f.continuous.aestronglyMeasurable,
    integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hmass : Q.real {I} = (((n + 1 : ℕ) : ℝ) ^ m)⁻¹ := by
    simp [Q, U, measureReal_def, Measure.pi_singleton, uniformOn_univ, ENNReal.toReal_add]
  rw [hmass, smul_eq_mul]
  congr 2
  rw [← map_uniform_index x n,
    integral_map (f := fun y : ℝ => y) (measurable_of_finite _).aemeasurable
      aestronglyMeasurable_id, integral_fintype Integrable.of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, one_div,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range x, Finset.sum_sub_distrib, Y]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hs, hm']
    rw [Real.sq_sqrt (Nat.cast_nonneg m)]

-- Positive variance is part of Theorem 2.1(a); the CLT used here also covers variance zero.
set_option linter.unusedVariables false in
/-- **Bickel–Freedman bootstrap central limit theorem for the mean** (P. J. Bickel and
D. A. Freedman, *Ann. Statist.* 9 (1981), Theorem 2.1(a)). Let `X₀, X₁, …` be i.i.d. real
random variables with finite positive variance `σ²`, and let `μ_n` be the mean of the first
`n + 1` of them. Along almost every sample sequence, as `n` and `m` tend to infinity jointly,
the conditional law of `√m (μ*_m - μ_n)` given the data converges weakly to `N(0, σ²)`; here the
conditional expectation of `f(√m (μ*_m - μ_n))` is the average over all resampling maps
`I : Fin m → Fin (n + 1)`. -/
theorem bootstrap_mean_tendsto_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) {σsq : ℝ≥0} (hvar : variance (X 0) P = σsq) (hpos : 0 < σsq) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun nm : ℕ × ℕ =>
        (((nm.1 + 1 : ℕ) : ℝ) ^ nm.2)⁻¹ * ∑ I : Fin nm.2 → Fin (nm.1 + 1),
          f (Real.sqrt nm.2 * ((nm.2 : ℝ)⁻¹ * ∑ j, X (I j) ω -
            ((nm.1 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (nm.1 + 1), X i ω)))
      (atTop ×ˢ atTop) (𝓝 (∫ x, f x ∂(gaussianReal 0 σsq))) := by
  let μ : ProbabilityMeasure ℝ := ProbabilityMeasure.map ⟨P, inferInstance⟩ (X 0)
  have hμ : MemLp id 2 (μ : Measure ℝ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hmeas 0).aemeasurable).2 hL2
  have hmoment : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure ℝ) < ∞ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (f := id) hμ.aestronglyMeasurable
    have ht : eLpNorm id 2 (μ : Measure ℝ) ^ (2 : ℝ) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) hμ.ne
    norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
    exact h ▸ ht
  have hF (x : ℕ → ℝ) (n : ℕ) : MemLp id 2 (empirical x n : Measure ℝ) := by
    rw [← map_uniform_index]
    apply (memLp_map_measure_iff aestronglyMeasurable_id (measurable_of_finite _).aemeasurable).2
    exact (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2
      Integrable.of_finite
  have hw := tendsto_wasserstein_empirical (p := 2) one_le_two hmeas hindep hident μ rfl
    hmoment (fun n ω => empirical (fun i => X i ω) n)
    (fun n ω => toMeasure_sampleEmpiricalMeasure _ (Nat.succ_ne_zero n))
  have hc := normalized_tendsto hmeas hindep hident hL2 hvar μ rfl
  filter_upwards [hw] with ω hω
  intro f
  have hj := joint_limit (empirical (fun i => X i ω)) μ _ (hF _) hμ hω hc
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hj f).congr
    fun nm => integral_normalized_empirical (fun i => X i ω) nm.1 nm.2 f

end MathlibExt.Probability.Statistics.BootstrapWanted
