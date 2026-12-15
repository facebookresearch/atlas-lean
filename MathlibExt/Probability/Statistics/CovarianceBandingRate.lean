/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CovarianceBanding
public import MathlibExt.Probability.Statistics.PCA
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Probability.HighDimensionalStatistics
import MathlibExt.Probability.SubExponential
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Bickel–Levina rate for the banded sample covariance

Let `X₁, …, X_n` be i.i.d. `N(0, Σ)` vectors in `ℝ^{p_n}`, where `p_n ≥ 2`, `log p_n / n → 0`
and `Σ` lies in the bandable class `U(ε₀, α, C)` with `ε₀, α, C > 0`. Banding the sample
covariance `Σ̂ = n⁻¹ ∑_i (X_i - X̄)(X_i - X̄)ᵀ` at the width
`k_n = ⌈(n⁻¹ log p_n)^{-1/(2(α+1))}⌉` estimates `Σ`, and `Σ⁻¹` after inversion, in operator norm
at the rate `r_n = (n⁻¹ log p_n)^{α/(2(α+1))}`, uniformly over the class. This is Bickel and
Levina's Theorem 1, in the regime `log p_n / n → 0` of their abstract and proof, for this choice
of `k_n`; they allow any `k_n ≍ (n⁻¹ log p_n)^{-1/(2(α+1))}`.

## Main results

* `banded_sampleCovariance_rate`: the uniform `O_P(r_n)` bounds for `‖B_{k_n}(Σ̂) - Σ‖` and
  `‖B_{k_n}(Σ̂)⁻¹ - Σ⁻¹‖`.

## Proof outline

The proof follows the structure of Bickel and Levina's proof of Theorem 1, with explicit
constants, and with the sub-exponential tail bounds of `MathlibExt.Probability.SubExponential`
and the centred `χ²₁` bound of `MathlibExt.Probability.HighDimensionalStatistics` in place of
their Lemma A.3.

* Entrywise concentration. By polarization, as in their proof of Lemma A.3,
  `Σ̂ⱼₖ - σⱼₖ = (Aⱼₖ⁺ - Aⱼₖ⁻) / 4 - X̄ⱼ X̄ₖ`, where `Aⱼₖ^±` is the mean of the `n` i.i.d.
  variables `(Xᵢⱼ ± Xᵢₖ)² - (eⱼ ± eₖ)ᵀ Σ (eⱼ ± eₖ)`. Each of these is a scaled centred `χ²₁`
  variable, sub-exponential with parameters `(2V, 4V)` for `V = 4 / ε₀`, and each coordinate
  `Xᵢⱼ` is centred Gaussian with variance at most `V`. The sub-exponential tail bounds give
  `P(|Σ̂ⱼₖ - σⱼₖ| ≥ t) ≤ 8 exp (-n t² / (8 V²))` for `0 ≤ t ≤ V`, uniformly over the class.
* Union bound. At `t = M (n⁻¹ log p)^{1/2}`, which is at most `V` for large `n`, the union over
  the `p²` entries has probability at most `8 p^{2 - M² / (8 V²)}`, which is at most `η` for `M`
  large since `p ≥ 2`.
* Deterministic step. Off this event, `norm_band_le` bounds the variance term
  `‖B_k(Σ̂ - Σ)‖` by `(2k + 1) t` and `norm_band_sub_le_of_mem_bandableClass` bounds the bias
  `‖B_k(Σ) - Σ‖` by `C k^{-α}`; at `k = k_n` their sum is at most `(6M + C) r_n`.
* Inverse. On the class, `‖Σ x‖ ≥ ε₀ ‖x‖`. Off the event above and for large `n`,
  `B = B_{k_n}(Σ̂)` satisfies `‖B - Σ‖ ≤ ε₀ / 2`, since `r_n → 0`. Then `B` is invertible with
  `‖B⁻¹‖ ≤ 2 / ε₀`, and `B⁻¹ - Σ⁻¹ = B⁻¹ (Σ - B) Σ⁻¹` gives `‖B⁻¹ - Σ⁻¹‖ ≤ (2 / ε₀²) ‖B - Σ‖`.
  So the convention that a singular matrix has inverse `0` plays no role off that event.

## Implementation notes

`banded_sampleCovariance_rate` keeps the full name, statement and docstring it had in the wanted
module `WantedExt.Probability.Statistics.CovarianceBandingWanted`, so its namespace still reads
`CovarianceBandingWanted`.

## References

* [P. J. Bickel and E. Levina, *Regularized estimation of large covariance matrices*
  (Theorem 1, its proof in the Appendix, and Lemma A.3)][bickel2008regularized]
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.L2Operator

open MathlibExt.Probability.Statistics.CovarianceBanding

namespace MathlibExt.Probability.Statistics.CovarianceBandingWanted

section Helpers

open scoped NNReal InnerProductSpace
open MathlibExt.Probability.HighDimensionalStatisticsWanted
  (hasSubexponentialMGF_sq_sub_one_gaussianReal)

/-- Sub-exponential parameters can be enlarged. -/
private lemma hasSubexponentialMGF_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} {ν α ν' α' : ℝ≥0} (h : HasSubexponentialMGF X ν α μ) (hν : ν ≤ ν')
    (hα : α ≤ α') : HasSubexponentialMGF X ν' α' μ := by
  have hα' : ∀ t : ℝ, (α' : ℝ) * |t| < 1 → (α : ℝ) * |t| < 1 := fun t ht ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hα) (abs_nonneg t)) ht
  refine ⟨fun t ht ↦ h.integrable_exp_mul t (hα' t ht), fun t ht ↦ ?_⟩
  refine (h.mgf_le t (hα' t ht)).trans (Real.exp_le_exp.mpr ?_)
  have : (ν : ℝ) ≤ ν' := by exact_mod_cast hν
  gcongr

/-- Scaling a sub-exponential variable by `c ≥ 0` scales both of its parameters by `c`. -/
private lemma hasSubexponentialMGF_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {ν α : ℝ≥0} (h : HasSubexponentialMGF X ν α μ) (c : ℝ≥0) :
    HasSubexponentialMGF (fun ω ↦ (c : ℝ) * X ω) (c * ν) (c * α) μ := by
  have hct : ∀ t : ℝ, ((c * α : ℝ≥0) : ℝ) * |t| < 1 → (α : ℝ) * |c * t| < 1 := fun t ht ↦ by
    rw [abs_mul, NNReal.abs_eq]
    push_cast at ht
    linarith
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have heq : (fun ω ↦ Real.exp (t * ((c : ℝ) * X ω))) = fun ω ↦ Real.exp ((c * t) * X ω) := by
      funext ω
      congr 1
      ring
    rw [heq]
    exact h.integrable_exp_mul (c * t) (hct t ht)
  · rw [mgf_const_mul]
    refine (h.mgf_le (c * t) (hct t ht)).trans (le_of_eq ?_)
    push_cast
    congr 1
    ring

/-- A partial converse of `HasSubexponentialMGF.of_map`, for measurable maps. -/
private lemma hasSubexponentialMGF_map {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω'} {Y : Ω' → Ω} {X : Ω → ℝ} {ν α : ℝ≥0}
    (hY : Measurable Y) (hX : Measurable X) (h : HasSubexponentialMGF (X ∘ Y) ν α μ) :
    HasSubexponentialMGF X ν α (μ.map Y) := by
  have hm : ∀ t : ℝ, Measurable fun ω ↦ Real.exp (t * X ω) := fun t ↦ by fun_prop
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [integrable_map_measure (hm t).aestronglyMeasurable hY.aemeasurable]
    exact h.integrable_exp_mul t ht
  · rw [mgf_map hY.aemeasurable (hm t).aestronglyMeasurable]
    exact h.mgf_le t ht

/-- The law of `⟪w, x⟫` under `N(0, S)` is `N(0, wᵀ S w)`. -/
private lemma map_inner_multivariateGaussian {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin p)) :
    (multivariateGaussian 0 S).map (fun x ↦ ⟪w, x⟫_ℝ) =
      gaussianReal 0 (w.ofLp ⬝ᵥ S *ᵥ w.ofLp).toNNReal := by
  have hL : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪w, x⟫_ℝ) = ⇑(innerSL ℝ w) := by
    ext x
    simp [innerSL_apply_apply]
  rw [hL, IsGaussian.map_eq_gaussianReal,
    ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero, ← hL,
    ← covariance_self (by fun_prop),
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS]

/-- Two-sided tail bound for the mean of `n` i.i.d. sub-exponential variables: if `f` is
sub-exponential with parameters `(ν, α)` under `μ`, `0 ≤ s` and `α s ≤ ν²`, then
`P(s ≤ |n⁻¹ ∑ᵢ f(Xᵢ)|) ≤ 2 exp (-n s² / (2 ν²))` under `μ^n`. -/
private lemma measureReal_abs_mean_ge_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f) {ν α : ℝ≥0}
    (h : HasSubexponentialMGF f ν α μ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hsα : α * s ≤ ν ^ 2) :
    (Measure.pi fun _ : Fin n ↦ μ).real {X | s ≤ |(n : ℝ)⁻¹ * ∑ i, f (X i)|} ≤
      2 * Real.exp (-n * s ^ 2 / (2 * ν ^ 2)) := by
  set P := Measure.pi fun _ : Fin n ↦ μ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    linarith [measureReal_le_one (μ := P) (s := {X | s ≤ |((0 : ℕ) : ℝ)⁻¹ * ∑ i, f (X i)|})]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set Y : Fin n → (Fin n → E) → ℝ := fun i X ↦ f (X i) with hY
  have hind : iIndepFun Y P := iIndepFun_pi (X := fun _ ↦ f) fun _ ↦ hf.aemeasurable
  have hmeas : ∀ i, Measurable (Y i) := fun i ↦ hf.comp (measurable_pi_apply i)
  have hsub : ∀ i, HasSubexponentialMGF (Y i) ν α P := fun i ↦ by
    have hi := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    exact HasSubexponentialMGF.of_map (X := f) hi.measurable.aemeasurable
      (by rw [hi.map_eq]; exact h)
  have hT := HasSubexponentialMGF.sum_of_iIndepFun hind hmeas (s := Finset.univ)
    fun i _ ↦ hsub i
  have hν : ((NNReal.sqrt (∑ _i : Fin n, ν ^ 2) : ℝ≥0) : ℝ) ^ 2 = n * ν ^ 2 := by
    rw [Real.coe_sqrt, Real.sq_sqrt (NNReal.coe_nonneg _)]
    simp [Finset.sum_const, Finset.card_univ]
  set T := ∑ i, Y i with hT_def
  have hTX : ∀ X, T X = ∑ i, f (X i) := fun X ↦ by simp [hT_def, hY, Finset.sum_apply]
  have hsubset : {X | s ≤ |(n : ℝ)⁻¹ * ∑ i, f (X i)|} ⊆
      {X | n * s ≤ T X} ∪ {X | n * s ≤ (-T) X} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, hTX] at hX ⊢
    rw [abs_mul, abs_inv, abs_of_pos hn', inv_mul_eq_div, le_div_iff₀ hn', mul_comm] at hX
    rcases le_abs'.mp hX with h | h
    · right; linarith
    · left; exact h
  have htα : (α : ℝ) * (n * s) ≤ ((NNReal.sqrt (∑ _i : Fin n, ν ^ 2) : ℝ≥0) : ℝ) ^ 2 := by
    rw [hν]
    nlinarith
  have hup := hT.measureReal_ge_le_of_le (by positivity) htα
  have hlow := hT.neg.measureReal_ge_le_of_le (by positivity) htα
  have hval : -(n * s) ^ 2 / (2 * ((NNReal.sqrt (∑ _i : Fin n, ν ^ 2) : ℝ≥0) : ℝ) ^ 2) =
      -n * s ^ 2 / (2 * ν ^ 2) := by
    rw [hν, show -((n : ℝ) * s) ^ 2 = n * (-n * s ^ 2) by ring,
      show 2 * ((n : ℝ) * ν ^ 2) = n * (2 * ν ^ 2) by ring, mul_div_mul_left _ _ hn'.ne']
  rw [hval] at hup hlow
  calc P.real {X | s ≤ |(n : ℝ)⁻¹ * ∑ i, f (X i)|}
      ≤ P.real ({X | n * s ≤ T X} ∪ {X | n * s ≤ (-T) X}) := measureReal_mono hsubset
    _ ≤ P.real {X | n * s ≤ T X} + P.real {X | n * s ≤ (-T) X} := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- `⟪w, x⟫² - wᵀ S w` is sub-exponential with parameters `(2V, 4V)` under `N(0, S)` when
`wᵀ S w ≤ V`. -/
private lemma hasSubexponentialMGF_inner_sq_sub {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin p)) {V : ℝ}
    (hV : w.ofLp ⬝ᵥ S *ᵥ w.ofLp ≤ V) :
    HasSubexponentialMGF (fun x : EuclideanSpace ℝ (Fin p) ↦
        ⟪w, x⟫_ℝ ^ 2 - w.ofLp ⬝ᵥ S *ᵥ w.ofLp)
      (2 * V.toNNReal) (4 * V.toNNReal) (multivariateGaussian 0 S) := by
  set q := w.ofLp ⬝ᵥ S *ᵥ w.ofLp
  have hq : 0 ≤ q := by simpa using hS.dotProduct_mulVec_nonneg w.ofLp
  have hcomp : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪w, x⟫_ℝ ^ 2 - q) =
      (fun y : ℝ ↦ y ^ 2 - q) ∘ fun x ↦ ⟪w, x⟫_ℝ := rfl
  rw [hcomp]
  refine HasSubexponentialMGF.of_map (by fun_prop) ?_
  have hmap : gaussianReal 0 q.toNNReal = (gaussianReal 0 1).map (fun x ↦ √q * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hq, hq]
  rw [map_inner_multivariateGaussian hS w, hmap]
  refine hasSubexponentialMGF_map (by fun_prop) (by fun_prop) ?_
  have hfun : ((fun y : ℝ ↦ y ^ 2 - q) ∘ fun x ↦ √q * x) =
      fun x ↦ ((q.toNNReal : ℝ≥0) : ℝ) * (x ^ 2 - 1) := by
    funext x
    simp only [Function.comp_apply, Real.coe_toNNReal _ hq, mul_pow, Real.sq_sqrt hq]
    ring
  rw [hfun]
  have hqV : q.toNNReal ≤ V.toNNReal := Real.toNNReal_le_toNNReal hV
  refine hasSubexponentialMGF_mono (hasSubexponentialMGF_const_mul
    hasSubexponentialMGF_sq_sub_one_gaussianReal q.toNNReal) ?_ ?_
  · rw [mul_comm]
    gcongr
  · rw [mul_comm]
    gcongr

/-- The coordinate `x j` is sub-Gaussian, hence sub-exponential with parameters `(√V, 0)`, under
`N(0, S)` when `S j j ≤ V`. -/
private lemma hasSubexponentialMGF_eval {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (j : Fin p) {V : ℝ} (hV : S j j ≤ V) :
    HasSubexponentialMGF (fun x : EuclideanSpace ℝ (Fin p) ↦ x j) (NNReal.sqrt V.toNNReal) 0
      (multivariateGaussian 0 S) := by
  have hj := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j)
  have h1 : HasSubgaussianMGF (fun y : ℝ ↦ y) (S j j).toNNReal
      (gaussianReal 0 (S j j).toNNReal) :=
    ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by simp [mgf_fun_id_gaussianReal]⟩
  have h2 := hasSubexponentialMGF_mono (h1.hasSubexponentialMGF 0)
    (NNReal.sqrt_le_sqrt.mpr (Real.toNNReal_le_toNNReal hV)) le_rfl
  exact HasSubexponentialMGF.of_map (X := fun y : ℝ ↦ y) hj.measurable.aemeasurable
    (by rw [hj.map_eq]; simpa using h2)

/-- The entries of `n⁻¹ (X - X̄)ᵀ (X - X̄)`: `Σ̂ⱼₖ = n⁻¹ ∑ᵢ Xᵢⱼ Xᵢₖ - X̄ⱼ X̄ₖ`. -/
private lemma sampleCov_apply_eq {n p : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (j k : Fin p) :
    ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j ↦ X i j))ᵀ *
        PCA.center (Matrix.of fun i j ↦ X i j))) j k =
      (n : ℝ)⁻¹ * ∑ i, X i j * X i k -
        ((n : ℝ)⁻¹ * ∑ i, X i j) * ((n : ℝ)⁻¹ * ∑ i, X i k) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, PCA.center,
    PCA.colMean, Matrix.of_apply, smul_eq_mul]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `⟪e_j + e_k, x⟫ = x_j + x_k`. -/
private lemma inner_single_add_single {p : ℕ} (j k : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k 1, x⟫_ℝ = x j + x k := by
  simp [inner_add_left, EuclideanSpace.inner_single_left]

/-- `⟪e_j - e_k, x⟫ = x_j - x_k`. -/
private lemma inner_single_sub_single {p : ℕ} (j k : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k 1, x⟫_ℝ = x j - x k := by
  simp [inner_sub_left, EuclideanSpace.inner_single_left]

/-- Polarization: `(e_j + e_k)ᵀ S (e_j + e_k) - (e_j - e_k)ᵀ S (e_j - e_k) = 4 S j k` for a
symmetric `S`. -/
private lemma quad_add_sub_quad_sub {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (j k : Fin p) :
    (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k 1).ofLp ⬝ᵥ S *ᵥ
        (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k 1).ofLp -
      (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k 1).ofLp ⬝ᵥ S *ᵥ
        (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k 1).ofLp = 4 * S j k := by
  simp only [EuclideanSpace.single, WithLp.ofLp_add, WithLp.ofLp_sub, PiLp.ofLp_single,
    Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub,
    sub_dotProduct, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
  rw [hS.apply k j]
  ring

/-- `wᵀ w = ‖w‖²` in Euclidean space. -/
private lemma dotProduct_ofLp_self {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) :
    w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- `‖e_j + e_k‖ ≤ 2`. -/
private lemma norm_single_add_single_le {p : ℕ} (j k : Fin p) :
    ‖EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k 1‖ ≤ 2 := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]
  norm_num

/-- `‖e_j - e_k‖ ≤ 2`. -/
private lemma norm_single_sub_single_le {p : ℕ} (j k : Fin p) :
    ‖EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]
  norm_num

/-- A member of the bandable class is positive semidefinite. -/
private lemma posSemidef_of_mem_bandableClass {p : ℕ} {ε₀ α C : ℝ} (hε₀ : 0 < ε₀)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ bandableClass ε₀ α C) : S.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS.1)
    fun x ↦ ?_
  have hxx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
  simpa using (mul_nonneg hε₀.le hxx).trans (hS.2.1 x).1

/-- On the bandable class, `wᵀ S w ≤ 4 / ε₀` whenever `‖w‖ ≤ 2`. -/
private lemma quad_le_of_mem_bandableClass {p : ℕ} {ε₀ α C : ℝ} (hε₀ : 0 < ε₀)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ bandableClass ε₀ α C)
    {w : EuclideanSpace ℝ (Fin p)} (hw : ‖w‖ ≤ 2) :
    w.ofLp ⬝ᵥ S *ᵥ w.ofLp ≤ 4 / ε₀ := by
  refine (hS.2.1 w.ofLp).2.trans ?_
  rw [dotProduct_ofLp_self, div_eq_inv_mul]
  gcongr
  nlinarith [norm_nonneg w]

/-- On the bandable class, `S j j ≤ 4 / ε₀`. -/
private lemma diag_le_of_mem_bandableClass {p : ℕ} {ε₀ α C : ℝ} (hε₀ : 0 < ε₀)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ bandableClass ε₀ α C) (j : Fin p) :
    S j j ≤ 4 / ε₀ := by
  have h := quad_le_of_mem_bandableClass hε₀ hS (w := EuclideanSpace.single j (1 : ℝ))
    (by simp [EuclideanSpace.single, PiLp.norm_single])
  simpa [EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one,
    single_one_dotProduct] using h

/-- Tail bound for one entry of `Σ̂ - S`, uniformly over the bandable class: with `V = 4 / ε₀`
and `0 ≤ t ≤ V`, `P(t ≤ |Σ̂ⱼₖ - Sⱼₖ|) ≤ 8 exp (-n t² / (8 V²))`. -/
private lemma measureReal_entry_ge_le {n p : ℕ} (hn : 0 < n) {ε₀ α C : ℝ} (hε₀ : 0 < ε₀)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ bandableClass ε₀ α C) (j k : Fin p) {t : ℝ}
    (ht : 0 ≤ t) (htV : t ≤ 4 / ε₀) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
        {X | t ≤ |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j ↦ X i j))ᵀ *
          PCA.center (Matrix.of fun i j ↦ X i j))) j k - S j k|} ≤
      8 * Real.exp (-n * t ^ 2 / (8 * (4 / ε₀) ^ 2)) := by
  set V : ℝ := 4 / ε₀
  have hV : 0 < V := by positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSp := posSemidef_of_mem_bandableClass hε₀ hS
  set qp := (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k 1).ofLp ⬝ᵥ S *ᵥ
    (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k 1).ofLp
  set qm := (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k 1).ofLp ⬝ᵥ S *ᵥ
    (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k 1).ofLp
  have hqpV : qp ≤ V := quad_le_of_mem_bandableClass hε₀ hS (norm_single_add_single_le j k)
  have hqmV : qm ≤ V := quad_le_of_mem_bandableClass hε₀ hS (norm_single_sub_single_le j k)
  have hpol : qp - qm = 4 * S j k := quad_add_sub_quad_sub hS.1 j k
  have hfp : HasSubexponentialMGF (fun x : EuclideanSpace ℝ (Fin p) ↦ (x j + x k) ^ 2 - qp)
      (2 * V.toNNReal) (4 * V.toNNReal) (multivariateGaussian 0 S) := by
    simpa only [inner_single_add_single] using hasSubexponentialMGF_inner_sq_sub hSp
      (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k 1) hqpV
  have hfm : HasSubexponentialMGF (fun x : EuclideanSpace ℝ (Fin p) ↦ (x j - x k) ^ 2 - qm)
      (2 * V.toNNReal) (4 * V.toNNReal) (multivariateGaussian 0 S) := by
    simpa only [inner_single_sub_single] using hasSubexponentialMGF_inner_sq_sub hSp
      (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k 1) hqmV
  have hej := hasSubexponentialMGF_eval hSp j (diag_le_of_mem_bandableClass hε₀ hS j)
  have hek := hasSubexponentialMGF_eval hSp k (diag_le_of_mem_bandableClass hε₀ hS k)
  have hVc : ((V.toNNReal : ℝ≥0) : ℝ) = V := Real.coe_toNNReal _ hV.le
  have h2V : ((2 * V.toNNReal : ℝ≥0) : ℝ) ^ 2 = 4 * V ^ 2 := by
    push_cast
    rw [hVc]
    ring
  have hsqV : ((NNReal.sqrt V.toNNReal : ℝ≥0) : ℝ) ^ 2 = V := by
    rw [Real.coe_sqrt, Real.sq_sqrt (NNReal.coe_nonneg _), hVc]
  have hcond : ((4 * V.toNNReal : ℝ≥0) : ℝ) * t ≤ ((2 * V.toNNReal : ℝ≥0) : ℝ) ^ 2 := by
    rw [h2V]
    push_cast
    rw [hVc]
    nlinarith
  have hs : 0 ≤ √(t / 2) := Real.sqrt_nonneg _
  have hs0 : ((0 : ℝ≥0) : ℝ) * √(t / 2) ≤ ((NNReal.sqrt V.toNNReal : ℝ≥0) : ℝ) ^ 2 := by
    rw [NNReal.coe_zero, zero_mul]
    positivity
  have hAp := measureReal_abs_mean_ge_le (by fun_prop) hfp n ht hcond
  have hAm := measureReal_abs_mean_ge_le (by fun_prop) hfm n ht hcond
  have hMj := measureReal_abs_mean_ge_le (by fun_prop) hej n hs hs0
  have hMk := measureReal_abs_mean_ge_le (by fun_prop) hek n hs hs0
  rw [h2V, show 2 * (4 * V ^ 2) = 8 * V ^ 2 by ring] at hAp hAm
  rw [hsqV, Real.sq_sqrt (by positivity)] at hMj hMk
  have hexp : Real.exp (-n * (t / 2) / (2 * V)) ≤ Real.exp (-n * t ^ 2 / (8 * V ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hn'.le hV.le) ht) (by linarith : 0 ≤ 2 * V - t)]
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin p) |
        t ≤ |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j ↦ X i j))ᵀ *
          PCA.center (Matrix.of fun i j ↦ X i j))) j k - S j k|} ⊆
      (({X | t ≤ |(n : ℝ)⁻¹ * ∑ i, ((X i j + X i k) ^ 2 - qp)|} ∪
        {X | t ≤ |(n : ℝ)⁻¹ * ∑ i, ((X i j - X i k) ^ 2 - qm)|}) ∪
        {X | √(t / 2) ≤ |(n : ℝ)⁻¹ * ∑ i, X i j|}) ∪
        {X | √(t / 2) ≤ |(n : ℝ)⁻¹ * ∑ i, X i k|} := by
    intro X hX
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hX ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
    have hid : ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j ↦ X i j))ᵀ *
          PCA.center (Matrix.of fun i j ↦ X i j))) j k - S j k =
        ((n : ℝ)⁻¹ * ∑ i, ((X i j + X i k) ^ 2 - qp) -
          (n : ℝ)⁻¹ * ∑ i, ((X i j - X i k) ^ 2 - qm)) / 4 -
          ((n : ℝ)⁻¹ * ∑ i, X i j) * ((n : ℝ)⁻¹ * ∑ i, X i k) := by
      rw [sampleCov_apply_eq hn X j k, ← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ i, ((X i j + X i k) ^ 2 - qp) - ((X i j - X i k) ^ 2 - qm) =
          4 * (X i j * X i k) - 4 * S j k := fun i ↦ by
        rw [← hpol]
        ring
      simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [hid] at hX
    have hm : |(n : ℝ)⁻¹ * ∑ i, X i j| * |(n : ℝ)⁻¹ * ∑ i, X i k| < t / 2 := by
      calc |(n : ℝ)⁻¹ * ∑ i, X i j| * |(n : ℝ)⁻¹ * ∑ i, X i k| < √(t / 2) * √(t / 2) :=
            mul_lt_mul'' h3 h4 (abs_nonneg _) (abs_nonneg _)
        _ = t / 2 := Real.mul_self_sqrt (by positivity)
    have hle := abs_sub ((
        (n : ℝ)⁻¹ * ∑ i, ((X i j + X i k) ^ 2 - qp) -
          (n : ℝ)⁻¹ * ∑ i, ((X i j - X i k) ^ 2 - qm)) / 4)
        (((n : ℝ)⁻¹ * ∑ i, X i j) * ((n : ℝ)⁻¹ * ∑ i, X i k))
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hle
    have hle2 := abs_sub ((n : ℝ)⁻¹ * ∑ i, ((X i j + X i k) ^ 2 - qp))
        ((n : ℝ)⁻¹ * ∑ i, ((X i j - X i k) ^ 2 - qm))
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add_left (measureReal_union_le _ _) _
    _ ≤ _ := add_le_add_left (add_le_add_left (measureReal_union_le _ _) _) _
    _ ≤ 8 * Real.exp (-n * t ^ 2 / (8 * V ^ 2)) := by linarith

/-- The deterministic step: for `S` in the class with `α > 0` and `C ≥ 0`, if `0 < x ≤ 1`,
`M ≥ 0` and every entry of `T - S` is at most `M √x` in absolute value, then banding at
`k = ⌈x^{-1/(2(α+1))}⌉` gives `‖B_k(T) - S‖ ≤ (6M + C) x^{α/(2(α+1))}`. -/
private lemma norm_band_sub_le_rate {p : ℕ} {ε₀ α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {S T : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ bandableClass ε₀ α C) {x M : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hM : 0 ≤ M) (hentry : ∀ i j, |T i j - S i j| ≤ M * √x) :
    ‖band ⌈x ^ (-1 / (2 * (α + 1)))⌉₊ T - S‖ ≤ (6 * M + C) * x ^ (α / (2 * (α + 1))) := by
  set y := x ^ (-1 / (2 * (α + 1))) with hy
  set k := ⌈y⌉₊
  have hexp_neg : -1 / (2 * (α + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have hy1 : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 hexp_neg
  have hy0 : 0 < y := by linarith
  have hyk : y ≤ k := Nat.le_ceil y
  have hk0 : 0 < k := Nat.ceil_pos.mpr hy0
  have hky : (k : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hsplit : band k T - S = band k (T - S) + (band k S - S) := by
    rw [← band_sub]
    abel
  have hsx : 0 ≤ M * √x := by positivity
  have hvar : ‖band k (T - S)‖ ≤ (2 * k + 1) * (M * √x) :=
    norm_band_le k hsx fun i j ↦ by simpa [Matrix.sub_apply] using hentry i j
  have hbias : ‖band k S - S‖ ≤ C * (k : ℝ) ^ (-α) :=
    norm_band_sub_le_of_mem_bandableClass hC hS hk0
  have hyx : y * √x = x ^ (α / (2 * (α + 1))) := by
    rw [Real.sqrt_eq_rpow, hy, ← Real.rpow_add hx0]
    congr 1
    field_simp
    ring
  have hky' : (k : ℝ) ^ (-α) ≤ x ^ (α / (2 * (α + 1))) := by
    calc (k : ℝ) ^ (-α) ≤ y ^ (-α) := Real.rpow_le_rpow_of_nonpos hy0 hyk (by linarith)
      _ = x ^ (α / (2 * (α + 1))) := by
        rw [hy, ← Real.rpow_mul hx0.le]
        congr 1
        field_simp
  calc ‖band k T - S‖ = ‖band k (T - S) + (band k S - S)‖ := by rw [hsplit]
    _ ≤ ‖band k (T - S)‖ + ‖band k S - S‖ := norm_add_le _ _
    _ ≤ (2 * k + 1) * (M * √x) + C * (k : ℝ) ^ (-α) := add_le_add hvar hbias
    _ ≤ 6 * y * (M * √x) + C * x ^ (α / (2 * (α + 1))) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) hsx)
          (mul_le_mul_of_nonneg_left hky' hC)
    _ = (6 * M + C) * x ^ (α / (2 * (α + 1))) := by
        rw [← hyx]
        ring

/-- A matrix bounded below, `c ‖x‖ ≤ ‖A x‖` with `c > 0`, is invertible with `‖A⁻¹‖ ≤ c⁻¹`. -/
private lemma isUnit_and_norm_inv_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} {c : ℝ}
    (hc : 0 < c)
    (hA : ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) A x‖) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ c⁻¹ := by
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    have h0 : toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (u - v)) = 0 := by
      apply (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).injective
      simp [huv]
    have h1 := hA (WithLp.toLp 2 (u - v))
    rw [h0, norm_zero] at h1
    have h2 : ‖WithLp.toLp 2 (u - v)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 (u - v))]) (norm_nonneg _)
    rw [norm_eq_zero] at h2
    have h3 : u - v = 0 := by simpa using congrArg WithLp.ofLp h2
    exact sub_eq_zero.mp h3
  have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hu, ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
  have hy : toEuclideanCLM (𝕜 := ℝ) A (toEuclideanCLM (𝕜 := ℝ) A⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hu), map_one]
    rfl
  have h := hA (toEuclideanCLM (𝕜 := ℝ) A⁻¹ y)
  rw [hy] at h
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- Perturbation of the inverse on the bandable class: if `‖B - S‖ ≤ ε₀ / 2`, then `B` is
invertible and `‖B⁻¹ - S⁻¹‖ ≤ (2 / ε₀²) ‖B - S‖`. -/
private lemma norm_inv_sub_inv_le {p : ℕ} {ε₀ α C : ℝ} (hε₀ : 0 < ε₀)
    {S B : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ bandableClass ε₀ α C) (hB : ‖B - S‖ ≤ ε₀ / 2) :
    ‖B⁻¹ - S⁻¹‖ ≤ 2 / ε₀ ^ 2 * ‖B - S‖ := by
  have hSlow : ∀ x : EuclideanSpace ℝ (Fin p), ε₀ * ‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) S x‖ := by
    intro x
    have h1 := (hS.2.1 x.ofLp).1
    rw [dotProduct_ofLp_self, ← Matrix.inner_toEuclideanCLM] at h1
    have h2 := real_inner_le_norm x (toEuclideanCLM (𝕜 := ℝ) S x)
    rcases (norm_nonneg x).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact norm_nonneg _
    · nlinarith
  have hBlow : ∀ x : EuclideanSpace ℝ (Fin p),
      ε₀ / 2 * ‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) B x‖ := by
    intro x
    have h1 := hSlow x
    have h2 : ‖toEuclideanCLM (𝕜 := ℝ) (B - S) x‖ ≤ ε₀ / 2 * ‖x‖ :=
      ((toEuclideanCLM (𝕜 := ℝ) (B - S)).le_opNorm x).trans
        (by rw [← Matrix.cstar_norm_def]; gcongr)
    have h3 : toEuclideanCLM (𝕜 := ℝ) S x =
        toEuclideanCLM (𝕜 := ℝ) B x - toEuclideanCLM (𝕜 := ℝ) (B - S) x := by
      rw [map_sub, sub_apply]
      abel
    have h4 := norm_sub_le (toEuclideanCLM (𝕜 := ℝ) B x) (toEuclideanCLM (𝕜 := ℝ) (B - S) x)
    rw [← h3] at h4
    linarith
  obtain ⟨hSu, hSinv⟩ := isUnit_and_norm_inv_le hε₀ hSlow
  obtain ⟨hBu, hBinv⟩ := isUnit_and_norm_inv_le (by positivity : 0 < ε₀ / 2) hBlow
  rw [Matrix.inv_sub_inv (iff_of_true hBu hSu)]
  calc ‖B⁻¹ * (S - B) * S⁻¹‖ ≤ ‖B⁻¹‖ * ‖S - B‖ * ‖S⁻¹‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ (ε₀ / 2)⁻¹ * ‖B - S‖ * ε₀⁻¹ := by
        rw [norm_sub_rev]
        gcongr
    _ = 2 / ε₀ ^ 2 * ‖B - S‖ := by
        field_simp

end Helpers

/-- **Bickel–Levina rate for the banded sample covariance** (P. J. Bickel and E. Levina,
*Ann. Statist.* 36 (2008), Theorem 1). Let `p n ≥ 2` be dimensions with `log p_n / n → 0`, let
`ε₀, α, C > 0`, and for a sample `X₁, …, X_n` let `Σ̂ = n⁻¹ ∑_i (X_i - X̄)(X_i - X̄)ᵀ` (their
equation (1)). With `k_n = ⌈(n⁻¹ log p_n)^{-1/(2(α+1))}⌉` and
`r_n = (n⁻¹ log p_n)^{α/(2(α+1))}`, both `‖B_{k_n}(Σ̂) - Σ‖` and `‖B_{k_n}(Σ̂)⁻¹ - Σ⁻¹‖` are
`O_P(r_n)` uniformly over `Σ ∈ U(ε₀, α, C)` when `X_i` are i.i.d. `N(0, Σ)`: for every `η > 0`
there are `K` and `N` such that for all `n ≥ N` and all `Σ` in the class each of the two events
`{‖·‖ > K r_n}` has probability at most `η`. The hypothesis `log p_n / n → 0` is the regime of
the paper's abstract and of its proof (which uses tail bounds for `t ≍ (n⁻¹ log p)^{1/2}` small);
`p_n ≥ 2` keeps `log p_n > 0`. -/
public theorem banded_sampleCovariance_rate (p : ℕ → ℕ) (hp : ∀ n, 2 ≤ p n)
    (hlog : Tendsto (fun n : ℕ => Real.log (p n) / n) atTop (𝓝 0))
    {ε₀ α C : ℝ} (hε₀ : 0 < ε₀) (hα : 0 < α) (hC : 0 < C) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ S ∈ bandableClass (p := p n) ε₀ α C,
      (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
          {X | K * (Real.log (p n) / n) ^ (α / (2 * (α + 1))) <
            ‖band ⌈(Real.log (p n) / n) ^ (-1 / (2 * (α + 1)))⌉₊
                ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j => X i j))ᵀ *
                  PCA.center (Matrix.of fun i j => X i j))) - S‖} ≤ ENNReal.ofReal η ∧
      (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
          {X | K * (Real.log (p n) / n) ^ (α / (2 * (α + 1))) <
            ‖(band ⌈(Real.log (p n) / n) ^ (-1 / (2 * (α + 1)))⌉₊
                ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j => X i j))ᵀ *
                  PCA.center (Matrix.of fun i j => X i j))))⁻¹ - S⁻¹‖} ≤ ENNReal.ofReal η := by
  intro η hη
  set V : ℝ := 4 / ε₀
  have hV : 0 < V := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := 2 + 8 / (η * Real.log 2) with ha_def
  have ha : 0 < a := by
    have := div_pos (by norm_num : (0 : ℝ) < 8) (mul_pos hη hlog2)
    linarith
  set M : ℝ := √(8 * V ^ 2 * a)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 8 * V ^ 2 * a := Real.sq_sqrt (by positivity)
  set K₁ : ℝ := 6 * M + C
  set γ : ℝ := α / (2 * (α + 1))
  have hγ : 0 < γ := by positivity
  -- The conditions on `x_n = log p_n / n` that hold for all large `n`.
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.log (p n) / n < 1 := hlog.eventually_lt_const zero_lt_one
  have hev2 : ∀ᶠ n : ℕ in atTop, M * √(Real.log (p n) / n) < V := by
    have h : Tendsto (fun n : ℕ ↦ M * √(Real.log (p n) / n)) atTop (𝓝 (M * √0)) :=
      hlog.sqrt.const_mul M
    rw [Real.sqrt_zero, mul_zero] at h
    exact h.eventually_lt_const hV
  have hev3 : ∀ᶠ n : ℕ in atTop, K₁ * (Real.log (p n) / n) ^ γ < ε₀ / 2 := by
    have h : Tendsto (fun n : ℕ ↦ K₁ * (Real.log (p n) / n) ^ γ) atTop
        (𝓝 (K₁ * (0 : ℝ) ^ γ)) :=
      (hlog.rpow_const (Or.inr hγ.le)).const_mul K₁
    rw [Real.zero_rpow hγ.ne', mul_zero] at h
    exact h.eventually_lt_const (by positivity)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hev1.and (hev2.and (hev3.and (eventually_ge_atTop 1))))
  refine ⟨max K₁ (2 / ε₀ ^ 2 * K₁), N, fun n hn S hS ↦ ?_⟩
  obtain ⟨hx1, hMx, hKx, hn1⟩ := hN n hn
  set x : ℝ := Real.log (p n) / n with hx_def
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp2 : (2 : ℝ) ≤ p n := by exact_mod_cast hp n
  have hlogp : Real.log 2 ≤ Real.log (p n) := Real.log_le_log (by norm_num) hp2
  have hx0 : 0 < x := div_pos (by linarith) hn'
  set t : ℝ := M * √x with ht_def
  have ht0 : 0 ≤ t := by positivity
  set P := Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin (p n))) S
  -- The bad event: some entry of `Σ̂ - S` is at least `t = M √x_n`.
  set B : Set (Fin n → EuclideanSpace ℝ (Fin (p n))) := ⋃ j, ⋃ k,
    {X | t ≤ |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j ↦ X i j))ᵀ *
      PCA.center (Matrix.of fun i j ↦ X i j))) j k - S j k|} with hB_def
  have hexp_eq : -n * t ^ 2 / (8 * V ^ 2) = -(a * Real.log (p n)) := by
    rw [ht_def, mul_pow, Real.sq_sqrt hx0.le, hM2, hx_def]
    field_simp
  have h8 : 8 / η ≤ 8 / (η * Real.log 2) * Real.log (p n) := by
    calc 8 / η = 8 / (η * Real.log 2) * Real.log 2 := by field_simp
      _ ≤ 8 / (η * Real.log 2) * Real.log (p n) :=
          mul_le_mul_of_nonneg_left hlogp (div_nonneg (by norm_num) (mul_pos hη hlog2).le)
  have hfin : 8 * Real.exp (-(8 / η)) ≤ η := by
    have h1 : 8 / η ≤ Real.exp (8 / η) := by linarith [Real.add_one_le_exp (8 / η)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc (8 : ℝ) = η * (8 / η) := by field_simp
      _ ≤ η * Real.exp (8 / η) := mul_le_mul_of_nonneg_left h1 hη.le
  have hPB : P B ≤ ENNReal.ofReal η := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc P.real B
        ≤ ∑ j, P.real (⋃ k, {X : Fin n → EuclideanSpace ℝ (Fin (p n)) |
            t ≤ |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j ↦ X i j))ᵀ *
              PCA.center (Matrix.of fun i j ↦ X i j))) j k - S j k|}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ j, ∑ k, P.real {X : Fin n → EuclideanSpace ℝ (Fin (p n)) |
            t ≤ |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j ↦ X i j))ᵀ *
              PCA.center (Matrix.of fun i j ↦ X i j))) j k - S j k|} :=
          Finset.sum_le_sum fun j _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin (p n), ∑ _k : Fin (p n), 8 * Real.exp (-n * t ^ 2 / (8 * V ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            measureReal_entry_ge_le hn1 hε₀ hS j k ht0 hMx.le
      _ = (p n : ℝ) * ((p n : ℝ) * (8 * Real.exp (-(a * Real.log (p n))))) := by
          rw [hexp_eq]
          simp
      _ = 8 * Real.exp (-(8 / (η * Real.log 2) * Real.log (p n))) := by
          have hp_inv : (p n : ℝ) * Real.exp (-Real.log (p n)) = 1 := by
            rw [Real.exp_neg, Real.exp_log (by linarith)]
            field_simp
          have hsplit : Real.exp (-(a * Real.log (p n))) =
              Real.exp (-(8 / (η * Real.log 2) * Real.log (p n))) *
                (Real.exp (-Real.log (p n)) * Real.exp (-Real.log (p n))) := by
            rw [← Real.exp_add, ← Real.exp_add, ha_def]
            congr 1
            ring
          rw [hsplit]
          linear_combination (8 * Real.exp (-(8 / (η * Real.log 2) * Real.log (p n))) *
            ((p n : ℝ) * Real.exp (-Real.log (p n)) + 1)) * hp_inv
      _ ≤ 8 * Real.exp (-(8 / η)) := by
          gcongr
      _ ≤ η := hfin
  have hgood : ∀ X : Fin n → EuclideanSpace ℝ (Fin (p n)), X ∉ B →
      ‖band ⌈x ^ (-1 / (2 * (α + 1)))⌉₊ ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j ↦ X i j))ᵀ *
        PCA.center (Matrix.of fun i j ↦ X i j))) - S‖ ≤ K₁ * x ^ γ := by
    intro X hX
    simp only [hB_def, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hX
    exact norm_band_sub_le_rate hα hC.le hS hx0 hx1.le hM0 fun i j ↦ (hX i j).le
  have hxγ : 0 ≤ x ^ γ := by positivity
  constructor
  · refine le_trans (measure_mono ?_) hPB
    intro X hX
    by_contra hXB
    have h1 := hgood X hXB
    simp only [Set.mem_ofPred_eq] at hX
    have hKK : K₁ * x ^ γ ≤ max K₁ (2 / ε₀ ^ 2 * K₁) * x ^ γ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hxγ
    linarith
  · refine le_trans (measure_mono ?_) hPB
    intro X hX
    by_contra hXB
    have h1 := hgood X hXB
    have h2 := norm_inv_sub_inv_le hε₀ hS (h1.trans hKx.le)
    simp only [Set.mem_ofPred_eq] at hX
    have hKK : 2 / ε₀ ^ 2 * K₁ * x ^ γ ≤ max K₁ (2 / ε₀ ^ 2 * K₁) * x ^ γ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hxγ
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / ε₀ ^ 2)
    rw [← mul_assoc] at h3
    linarith

end MathlibExt.Probability.Statistics.CovarianceBandingWanted
