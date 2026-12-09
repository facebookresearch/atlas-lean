/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LinearBandit.LinUCB
public import MathlibExt.Probability.Statistics.Sequential.Ville
public import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Martingale.Basic

/-!
# Self-normalized bound for vector-valued martingales

This module proves the self-normalized bound for vector-valued martingales of Abbasi-Yadkori, Pál
and Szepesvári (Theorem 1 of the source): for conditionally `R`-sub-Gaussian noise `η_t` and
predictable vectors `X_t`, with probability at least `1 - δ`, for all `t` at once,
`S_tᵀ V̄_t⁻¹ S_t ≤ 2 R² log(det(V̄_t)^{1/2} det(V)^{-1/2} / δ)`, where
`V̄_t = V + ∑_{s=1}^t X_s X_sᵀ` and `S_t = ∑_{s=1}^t η_s X_s`.

## Main statements

* `self_normalized_bound`: the bound, for a filtration, with the conditional sub-Gaussian condition
  stated through conditional expectations.
* `measureReal_exists_le_quadratic_le`: the case `R = 1`, with the noise condition stated through
  integrals over the events of the filtration, and the event bounded in the non-strict form
  `S_tᵀ V̄_t⁻¹ S_t ≥ 2 log(1/δ) + log(det V̄_t / det V)` of Theorem 20.4 of Lattimore and
  Szepesvári, where `V = λ I`.

## Implementation notes

The proof is the method of mixtures of Lattimore and Szepesvári (proof of Theorem 20.4): the process
`M_t = (det V / det V̄_t)^{1/2} exp(S_tᵀ V̄_t⁻¹ S_t / 2)` is a nonnegative supermartingale with
`M_0 = 1`, and Ville's maximal inequality bounds the probability that it ever reaches `1/δ`.

Instead of the `d`-dimensional Gaussian integral that writes `M_t` as a mixture of exponential
supermartingales, the supermartingale property is checked one step at a time. By the matrix
determinant lemma and the Sherman–Morrison formula for quadratic forms (`quadratic_add_vecMulVec`),
`M_{t+1} = M_t R_t` with `R_t = (1 + w)^{-1/2} exp((w η² + 2 u η - u²) / (2 (1 + w)))`, where
`η = η_{t+1}`, and where `w = X_{t+1}ᵀ V̄_t⁻¹ X_{t+1}` and `u = X_{t+1}ᵀ V̄_t⁻¹ S_t` are known at
time `t`.
The factor is a one-dimensional Gaussian mixture, `R_t = E_z[exp(Λ η - Λ² / 2)]` with
`Λ = u + √w z` for a standard Gaussian variable `z` (`lintegral_gaussianReal_exp_mix`), so
Tonelli's theorem and the noise condition with the random multiplier `Λ`
(`lintegral_mul_exp_le_of_setIntegral`) give `∫_B M_{t+1} ≤ ∫_B M_t` for the events `B` of `𝓕_t`.
The noise condition with a random multiplier follows from the one with constant multipliers,
first for simple multipliers and then, by Fatou's lemma, for their limits.

In `self_normalized_bound`, the integrability of `e^{λ η_t}` is a hypothesis: the conditional
expectation of a function that is not integrable is `0`, so the bound on the conditional expectation
alone would not control `e^{λ η_t}`. When `R = 0`, every `η_t` vanishes almost surely; otherwise the
noise is divided by `R`.

## Conventions

Vectors of `ℝ^d` are functions `ι → ℝ` on a finite type `ι`. The random variables are indexed by
`ℕ` and the hypotheses are stated for `η (t + 1)` and `X (t + 1)`, so the values at `0` are never
read. The Gram matrix `V̄_t` is `ellipticalGram V (fun k ↦ X (k + 1) ω) t`, from
`CSLibExt.MachineLearning.LinearBandit.EllipticalPotential`.

## References

* Y. Abbasi-Yadkori, D. Pál and Cs. Szepesvári, *Improved Algorithms for Linear Stochastic
  Bandits*, Advances in Neural Information Processing Systems 24 (NIPS 2011), Section 3,
  Theorem 1 (p. 4).
  <https://proceedings.neurips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf>
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author
  copy), Section 20.1: Eq. (20.4) (p. 256), Lemma 20.3 (p. 259), and Theorem 20.4 and its proof
  (pp. 260–261). <https://tor-lattimore.com/downloads/book/book.pdf>
-/

@[expose] public section

namespace Cslib.MachineLearning.LinearBandit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology Matrix

/-! ### Conditionally sub-Gaussian noise with a random multiplier -/

section RandomMultiplier

variable {Ω : Type*} {G m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {η : Ω → ℝ}

-- One step of the noise condition, for a fixed multiplier `α` and an event `B` of `G`.
private theorem lintegral_exp_le_of_mem (hint : ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η ω)) μ)
    (hsub : ∀ α : ℝ, ∀ B, MeasurableSet[G] B →
      ∫ ω in B, Real.exp (α * η ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B)
    (α : ℝ) {B : Set Ω} (hB : MeasurableSet[G] B) :
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp (α * η ω - α ^ 2 / 2)) ∂μ ≤ μ B := by
  have hint' : Integrable (fun ω ↦ Real.exp (α * η ω - α ^ 2 / 2)) μ := by
    refine ((hint α).mul_const (Real.exp (-(α ^ 2 / 2)))).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [sub_eq_add_neg, Real.exp_add]
  rw [← ofReal_integral_eq_lintegral_ofReal hint'.integrableOn
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have h1 : ∫ ω in B, Real.exp (α * η ω - α ^ 2 / 2) ∂μ =
      Real.exp (-(α ^ 2 / 2)) * ∫ ω in B, Real.exp (α * η ω) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [h1, ← ofReal_measureReal (measure_ne_top μ B)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (-(α ^ 2 / 2)) * ∫ ω in B, Real.exp (α * η ω) ∂μ
      ≤ Real.exp (-(α ^ 2 / 2)) * (Real.exp (α ^ 2 / 2) * μ.real B) :=
        mul_le_mul_of_nonneg_left (hsub α B hB) (Real.exp_pos _).le
    _ = μ.real B := by rw [← mul_assoc, ← Real.exp_add]; simp

-- The noise condition for a fixed multiplier `α` against a `G`-measurable weight `Z`.
private theorem lintegral_mul_exp_le_of_const (hG : G ≤ m0) (hη : Measurable η)
    (hint : ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η ω)) μ)
    (hsub : ∀ α : ℝ, ∀ B, MeasurableSet[G] B →
      ∫ ω in B, Real.exp (α * η ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B)
    (α : ℝ) {Z : Ω → ℝ≥0∞} (hZ : Measurable[G] Z) :
    ∫⁻ ω, Z ω * ENNReal.ofReal (Real.exp (α * η ω - α ^ 2 / 2)) ∂μ ≤ ∫⁻ ω, Z ω ∂μ := by
  set g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (α * η ω - α ^ 2 / 2)) with hg_def
  have hg : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    exact (hη.const_mul α).sub_const _
  refine @Measurable.ennreal_induction Ω G (fun Z ↦ ∫⁻ ω, Z ω * g ω ∂μ ≤ ∫⁻ ω, Z ω ∂μ)
    ?_ ?_ ?_ Z hZ
  · intro c s hs
    have hs' : MeasurableSet s := hG _ hs
    have h1 : (fun ω ↦ s.indicator (fun _ ↦ c) ω * g ω) = s.indicator (fun ω ↦ c * g ω) := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    simp only [h1]
    rw [lintegral_indicator hs', lintegral_indicator_const hs', lintegral_const_mul c hg]
    gcongr
    exact lintegral_exp_le_of_mem hint hsub α hs
  · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂
    have hf₁' : Measurable f₁ := hf₁.mono hG le_rfl
    have hf₂' : Measurable f₂ := hf₂.mono hG le_rfl
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left (f := fun ω ↦ f₁ ω * g ω) (hf₁'.mul hg),
      lintegral_add_left (f := f₁) hf₁']
    exact add_le_add h₁ h₂
  · intro f hf hmono h
    have hf' : ∀ n, Measurable (f n) := fun n ↦ (hf n).mono hG le_rfl
    simp only [ENNReal.iSup_mul]
    have hmono' : Monotone fun n ω ↦ f n ω * g ω := fun i j hij ω ↦
      mul_le_mul' (hmono hij ω) le_rfl
    rw [lintegral_iSup (f := fun n ω ↦ f n ω * g ω) (fun n ↦ (hf' n).mul hg) hmono',
      lintegral_iSup hf' hmono]
    exact iSup_mono h

-- The noise condition for a `G`-simple multiplier.
private theorem lintegral_mul_exp_le_of_simpleFunc (hG : G ≤ m0) (hη : Measurable η)
    (hint : ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η ω)) μ)
    (hsub : ∀ α : ℝ, ∀ B, MeasurableSet[G] B →
      ∫ ω in B, Real.exp (α * η ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B)
    (Λ : @SimpleFunc Ω G ℝ) {Z : Ω → ℝ≥0∞} (hZ : Measurable[G] Z) :
    ∫⁻ ω, Z ω * ENNReal.ofReal (Real.exp (Λ ω * η ω - Λ ω ^ 2 / 2)) ∂μ ≤ ∫⁻ ω, Z ω ∂μ := by
  classical
  have hfib : ∀ q, Measurable[G] ((Λ ⁻¹' {q}).indicator Z) := fun q ↦
    hZ.indicator (@SimpleFunc.measurableSet_fiber Ω ℝ G Λ q)
  set R := @SimpleFunc.range Ω ℝ G Λ with hR
  have hmem : ∀ ω, Λ ω ∈ R := fun ω ↦ @SimpleFunc.mem_range_self Ω ℝ G Λ ω
  have hpt : ∀ ω, Z ω * ENNReal.ofReal (Real.exp (Λ ω * η ω - Λ ω ^ 2 / 2)) =
      ∑ q ∈ R, (Λ ⁻¹' {q}).indicator Z ω *
        ENNReal.ofReal (Real.exp (q * η ω - q ^ 2 / 2)) := by
    intro ω
    rw [Finset.sum_eq_single (Λ ω)]
    · simp [Set.indicator_of_mem]
    · intro q _ hq
      have : ω ∉ Λ ⁻¹' {q} := fun h ↦ hq (by simpa using h.symm)
      simp [Set.indicator_of_notMem this]
    · intro h
      exact absurd (hmem ω) h
  have hZsum : ∀ ω, Z ω = ∑ q ∈ R, (Λ ⁻¹' {q}).indicator Z ω := by
    intro ω
    rw [Finset.sum_eq_single (Λ ω)]
    · simp [Set.indicator_of_mem]
    · intro q _ hq
      have : ω ∉ Λ ⁻¹' {q} := fun h ↦ hq (by simpa using h.symm)
      simp [Set.indicator_of_notMem this]
    · intro h
      exact absurd (hmem ω) h
  simp_rw [hpt]
  conv_rhs => rw [show (fun ω ↦ Z ω) = fun ω ↦ ∑ q ∈ R, (Λ ⁻¹' {q}).indicator Z ω from
    funext hZsum]
  have hm1 : ∀ q ∈ R, Measurable fun ω ↦ (Λ ⁻¹' {q}).indicator Z ω *
      ENNReal.ofReal (Real.exp (q * η ω - q ^ 2 / 2)) := fun q _ ↦
    ((hfib q).mono hG le_rfl).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hη.const_mul q).sub_const _)))
  have hm2 : ∀ q ∈ R, Measurable fun ω ↦ (Λ ⁻¹' {q}).indicator Z ω := fun q _ ↦
    (hfib q).mono hG le_rfl
  rw [lintegral_finsetSum R hm1, lintegral_finsetSum R hm2]
  exact Finset.sum_le_sum fun q _ ↦
    lintegral_mul_exp_le_of_const hG hη hint hsub q (hfib q)

/- The noise condition for a `G`-measurable multiplier `Λ` against a `G`-measurable weight `Z`:
`∫⁻ Z e^{Λη - Λ²/2} ≤ ∫⁻ Z`. The multiplier is approximated by `G`-simple functions, and Fatou's
lemma passes to the limit. -/
private theorem lintegral_mul_exp_le_of_setIntegral (hG : G ≤ m0) (hη : Measurable η)
    (hint : ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η ω)) μ)
    (hsub : ∀ α : ℝ, ∀ B, MeasurableSet[G] B →
      ∫ ω in B, Real.exp (α * η ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B)
    {Λ : Ω → ℝ} (hΛ : Measurable[G] Λ) {Z : Ω → ℝ≥0∞} (hZ : Measurable[G] Z) :
    ∫⁻ ω, Z ω * ENNReal.ofReal (Real.exp (Λ ω * η ω - Λ ω ^ 2 / 2)) ∂μ ≤ ∫⁻ ω, Z ω ∂μ := by
  have hs : StronglyMeasurable[G] Λ := hΛ.stronglyMeasurable
  have hlim : ∀ ω, Tendsto (fun n ↦ Z ω *
      ENNReal.ofReal (Real.exp (hs.approx n ω * η ω - hs.approx n ω ^ 2 / 2))) atTop
      (𝓝 (Z ω * ENNReal.ofReal (Real.exp (Λ ω * η ω - Λ ω ^ 2 / 2)))) := by
    intro ω
    refine ENNReal.Tendsto.const_mul ?_ (Or.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    exact ((hs.tendsto_approx ω).mul tendsto_const_nhds).sub
      (((hs.tendsto_approx ω).pow 2).div_const 2)
  have hmeas : ∀ n, Measurable fun ω ↦ Z ω *
      ENNReal.ofReal (Real.exp (hs.approx n ω * η ω - hs.approx n ω ^ 2 / 2)) := by
    intro n
    have hΛn : Measurable (hs.approx n) :=
      (@SimpleFunc.measurable Ω ℝ G _ (hs.approx n)).mono hG le_rfl
    exact (hZ.mono hG le_rfl).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hΛn.mul hη).sub ((hΛn.pow_const 2).div_const 2))))
  calc ∫⁻ ω, Z ω * ENNReal.ofReal (Real.exp (Λ ω * η ω - Λ ω ^ 2 / 2)) ∂μ
      = ∫⁻ ω, liminf (fun n ↦ Z ω *
          ENNReal.ofReal (Real.exp (hs.approx n ω * η ω - hs.approx n ω ^ 2 / 2))) atTop ∂μ :=
        lintegral_congr fun ω ↦ ((hlim ω).liminf_eq).symm
    _ ≤ liminf (fun n ↦ ∫⁻ ω, Z ω *
          ENNReal.ofReal (Real.exp (hs.approx n ω * η ω - hs.approx n ω ^ 2 / 2)) ∂μ) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ ∫⁻ ω, Z ω ∂μ := liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
        lintegral_mul_exp_le_of_simpleFunc hG hη hint hsub (hs.approx n) hZ)

end RandomMultiplier

/-! ### A one-dimensional Gaussian mixture -/

section GaussianMixture

-- Completing the square: `-b x² + a x = a²/(4b) - b (x - a/(2b))²`.
private theorem exp_neg_mul_sq_add_mul {b : ℝ} (hb : 0 < b) (a x : ℝ) :
    Real.exp (-b * x ^ 2 + a * x) =
      Real.exp (a ^ 2 / (4 * b)) * Real.exp (-b * (x - a / (2 * b)) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

private theorem integrable_exp_neg_mul_sq_add_mul {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable fun x : ℝ ↦ Real.exp (-b * x ^ 2 + a * x) := by
  simp_rw [exp_neg_mul_sq_add_mul hb a]
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right (a / (2 * b))).const_mul _

private theorem integral_exp_neg_mul_sq_add_mul {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ x : ℝ, Real.exp (-b * x ^ 2 + a * x) = √(Real.pi / b) * Real.exp (a ^ 2 / (4 * b)) := by
  simp_rw [exp_neg_mul_sq_add_mul hb a]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x ↦ Real.exp (-b * x ^ 2)) (a / (2 * b)), integral_gaussian]
  ring

/- For `w ≥ 0` and a standard Gaussian variable `z`, the multiplier `Λ = u + √w z` gives
`E[exp(Λ e - Λ²/2)] = (1 + w)^{-1/2} exp((w e² + 2 u e - u²)/(2 (1 + w)))`. -/
private theorem lintegral_gaussianReal_exp_mix (u w e : ℝ) (hw : 0 ≤ w) :
    ∫⁻ z, ENNReal.ofReal (Real.exp ((u + √w * z) * e - (u + √w * z) ^ 2 / 2))
        ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((√(1 + w))⁻¹ *
        Real.exp ((w * e ^ 2 + 2 * u * e - u ^ 2) / (2 * (1 + w)))) := by
  have hb : (0 : ℝ) < (1 + w) / 2 := by positivity
  set a := √w * (e - u) with ha
  set c := u * e - u ^ 2 / 2 with hc
  have hmeas : Measurable fun z : ℝ ↦
      ENNReal.ofReal (Real.exp ((u + √w * z) * e - (u + √w * z) ^ 2 / 2)) := by
    fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas]
  have hpt : ∀ z : ℝ, (gaussianPDF 0 1 * fun z ↦
      ENNReal.ofReal (Real.exp ((u + √w * z) * e - (u + √w * z) ^ 2 / 2))) z =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp c *
        Real.exp (-((1 + w) / 2) * z ^ 2 + a * z)) := by
    intro z
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, mul_assoc,
      ← Real.exp_add]
    congr 3
    have hsq : (√w) ^ 2 = w := Real.sq_sqrt hw
    rw [ha, hc]
    linear_combination (-(z ^ 2) / 2) * hsq
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (((integrable_exp_neg_mul_sq_add_mul hb a)).const_mul _)
    (ae_of_all _ fun _ ↦ by positivity)]
  congr 1
  rw [integral_const_mul, integral_exp_neg_mul_sq_add_mul hb a]
  have hw1 : (0 : ℝ) < 1 + w := by linarith
  have hsqrt : √(Real.pi / ((1 + w) / 2)) = √(2 * Real.pi) * (√(1 + w))⁻¹ := by
    rw [show Real.pi / ((1 + w) / 2) = 2 * Real.pi / (1 + w) by field_simp, Real.sqrt_div' _ hw1.le,
      div_eq_mul_inv]
  rw [hsqrt]
  have h2pi : √(2 * Real.pi) ≠ 0 := by positivity
  have hexp : Real.exp c * Real.exp (a ^ 2 / (4 * ((1 + w) / 2))) =
      Real.exp ((w * e ^ 2 + 2 * u * e - u ^ 2) / (2 * (1 + w))) := by
    rw [← Real.exp_add]
    congr 1
    have hsq : (√w) ^ 2 = w := Real.sq_sqrt hw
    rw [ha, hc, mul_pow, hsq]
    field_simp
    ring
  calc (√(2 * Real.pi))⁻¹ * Real.exp c *
        (√(2 * Real.pi) * (√(1 + w))⁻¹ * Real.exp (a ^ 2 / (4 * ((1 + w) / 2))))
      = (√(2 * Real.pi))⁻¹ * √(2 * Real.pi) * (√(1 + w))⁻¹ *
          (Real.exp c * Real.exp (a ^ 2 / (4 * ((1 + w) / 2)))) := by ring
    _ = (√(1 + w))⁻¹ * Real.exp ((w * e ^ 2 + 2 * u * e - u ^ 2) / (2 * (1 + w))) := by
      rw [inv_mul_cancel₀ h2pi, one_mul, hexp]

end GaussianMixture

/-! ### Rank-one updates of the Gram matrix -/

section RankOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The quadratic form of a positive definite matrix's inverse is symmetric.
private theorem dotProduct_inv_mulVec_comm {V : Matrix ι ι ℝ} (hV : V.PosDef) (x y : ι → ℝ) :
    x ⬝ᵥ (V⁻¹ *ᵥ y) = y ⬝ᵥ (V⁻¹ *ᵥ x) := by
  have hT : (V⁻¹)ᵀ = V⁻¹ := by
    have h := hV.inv.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

private theorem inv_quadratic_nonneg {V : Matrix ι ι ℝ} (hV : V.PosDef) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (V⁻¹ *ᵥ x) := by
  simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg x

/- Sherman–Morrison for quadratic forms: with `w = Xᵀ V⁻¹ X` and `u = Xᵀ V⁻¹ S`, the quadratic
form of `S + e X` in `(V + X Xᵀ)⁻¹` is `Sᵀ V⁻¹ S + (w e² + 2 u e - u²)/(1 + w)`. -/
private theorem quadratic_add_vecMulVec {V : Matrix ι ι ℝ} (hV : V.PosDef) (X S : ι → ℝ) (e : ℝ) :
    (S + e • X) ⬝ᵥ ((V + Matrix.vecMulVec X X)⁻¹ *ᵥ (S + e • X)) =
      S ⬝ᵥ (V⁻¹ *ᵥ S) + ((X ⬝ᵥ (V⁻¹ *ᵥ X)) * e ^ 2 + 2 * (X ⬝ᵥ (V⁻¹ *ᵥ S)) * e -
        (X ⬝ᵥ (V⁻¹ *ᵥ S)) ^ 2) / (1 + X ⬝ᵥ (V⁻¹ *ᵥ X)) := by
  set w := X ⬝ᵥ (V⁻¹ *ᵥ X) with hw_def
  set u := X ⬝ᵥ (V⁻¹ *ᵥ S) with hu_def
  have hw : 0 ≤ w := inv_quadratic_nonneg hV X
  have hw1 : (1 + w) ≠ 0 := by positivity
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hV' : (V + Matrix.vecMulVec X X).PosDef := by
    have := Matrix.posSemidef_vecMulVec_self_star X
    simp only [star_trivial] at this
    exact hV.add_posSemidef this
  have hunit' : IsUnit (V + Matrix.vecMulVec X X).det := isUnit_iff_ne_zero.mpr hV'.det_pos.ne'
  set S' := S + e • X with hS'
  set t := X ⬝ᵥ (V⁻¹ *ᵥ S') with ht
  set y := V⁻¹ *ᵥ S' - (t / (1 + w)) • (V⁻¹ *ᵥ X) with hy_def
  have hVV : ∀ v, V *ᵥ (V⁻¹ *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hunit, Matrix.one_mulVec]
  have hy : (V + Matrix.vecMulVec X X) *ᵥ y = S' := by
    rw [Matrix.add_mulVec, hy_def, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hVV, hVV, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← ht, ← hw_def]
    field_simp
    ring
  have hinv : (V + Matrix.vecMulVec X X)⁻¹ *ᵥ S' = y := by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit', Matrix.one_mulVec]
  rw [hinv, hy_def, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hsym : S' ⬝ᵥ (V⁻¹ *ᵥ X) = t := dotProduct_inv_mulVec_comm hV S' X
  have ht' : t = u + e * w := by
    rw [ht, hS', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hSS : S' ⬝ᵥ (V⁻¹ *ᵥ S') = S ⬝ᵥ (V⁻¹ *ᵥ S) + 2 * e * u + e ^ 2 * w := by
    have hc : S ⬝ᵥ (V⁻¹ *ᵥ X) = u := dotProduct_inv_mulVec_comm hV S X
    rw [hS', Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hc]
    simp only [smul_eq_mul, ← hu_def, ← hw_def]
    ring
  rw [hsym, hSS, ht']
  field_simp
  ring

end RankOne

/-! ### Measurability -/

section Measurability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}

private theorem measurable_matrix_inv : Measurable fun A : Matrix ι ι ℝ ↦ A⁻¹ := by
  refine Matrix.measurable_iff.2 fun i j ↦ ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).mul
    (continuous_id.matrix_adjugate).measurable.eval_matrix

private theorem measurable_det : Measurable fun A : Matrix ι ι ℝ ↦ A.det :=
  (continuous_id.matrix_det).measurable

-- The Gram matrix of the first `t` vectors is measurable when they are.
private theorem measurable_ellipticalGram (V : Matrix ι ι ℝ) {X : ℕ → Ω → ι → ℝ} {t : ℕ}
    (hX : ∀ k < t, Measurable (X (k + 1))) :
    Measurable fun ω ↦ ellipticalGram V (fun k ↦ X (k + 1) ω) t := by
  refine Matrix.measurable_iff.2 fun i j ↦ ?_
  simp only [ellipticalGram, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine measurable_const.add (Finset.measurable_sum _ fun k hk ↦ ?_)
  have hk' := hX k (Finset.mem_range.1 hk)
  exact ((measurable_pi_apply i).comp hk').mul ((measurable_pi_apply j).comp hk')

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_noiseSum [Finite ι] {η : ℕ → Ω → ℝ} {X : ℕ → Ω → ι → ℝ} {t : ℕ}
    (hη : ∀ s ∈ Finset.Icc 1 t, Measurable (η s)) (hX : ∀ s ∈ Finset.Icc 1 t, Measurable (X s)) :
    Measurable fun ω ↦ ∑ s ∈ Finset.Icc 1 t, η s ω • X s ω :=
  Finset.measurable_sum _ fun s hs ↦ (hη s hs).smul (hX s hs)

private theorem measurable_dotProduct_inv_mulVec {A : Ω → Matrix ι ι ℝ} {x v : Ω → ι → ℝ}
    (hA : Measurable A) (hx : Measurable x) (hv : Measurable v) :
    Measurable fun ω ↦ x ω ⬝ᵥ ((A ω)⁻¹ *ᵥ v ω) := by
  have hB : Measurable fun ω ↦ (A ω)⁻¹ := measurable_matrix_inv.comp hA
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hx).mul ?_
  exact Finset.measurable_sum _ fun j _ ↦ hB.eval_matrix.mul ((measurable_pi_apply j).comp hv)

end Measurability

/-! ### The supermartingale -/

section Supermartingale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} {m0 : MeasurableSpace Ω}

-- The noise sum `S_t = ∑_{s=1}^t η_s X_s`.
private noncomputable def snSum (η : ℕ → Ω → ℝ) (X : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) : ι → ℝ :=
  ∑ s ∈ Finset.Icc 1 t, η s ω • X s ω

-- The Gram matrix `V̄_t = V + ∑_{s=1}^t X_s X_sᵀ`.
private noncomputable def snGram (V : Matrix ι ι ℝ) (X : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  ellipticalGram V (fun k ↦ X (k + 1) ω) t

-- The quadratic form `S_tᵀ V̄_t⁻¹ S_t`.
private noncomputable def snQuad (V : Matrix ι ι ℝ) (η : ℕ → Ω → ℝ) (X : ℕ → Ω → ι → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  snSum η X t ω ⬝ᵥ ((snGram V X t ω)⁻¹ *ᵥ snSum η X t ω)

-- The process `M_t = (det V / det V̄_t)^{1/2} exp(S_tᵀ V̄_t⁻¹ S_t / 2)`.
private noncomputable def snMart (V : Matrix ι ι ℝ) (η : ℕ → Ω → ℝ) (X : ℕ → Ω → ι → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  √(V.det / (snGram V X t ω).det) * Real.exp (snQuad V η X t ω / 2)

variable {V : Matrix ι ι ℝ} {η : ℕ → Ω → ℝ} {X : ℕ → Ω → ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem snSum_zero (ω : Ω) : snSum η X 0 ω = 0 := by
  simp [snSum]

omit [Fintype ι] [DecidableEq ι] in
private theorem snSum_succ (t : ℕ) (ω : Ω) :
    snSum η X (t + 1) ω = snSum η X t ω + η (t + 1) ω • X (t + 1) ω := by
  simp only [snSum]
  rw [Finset.sum_Icc_succ_top (by omega)]

private theorem snGram_succ (t : ℕ) (ω : Ω) :
    snGram V X (t + 1) ω = snGram V X t ω + Matrix.vecMulVec (X (t + 1) ω) (X (t + 1) ω) :=
  ellipticalGram_succ V _ t

private theorem snGram_posDef (hV : V.PosDef) (t : ℕ) (ω : Ω) : (snGram V X t ω).PosDef :=
  ellipticalGram_posDef hV _ t

private theorem snMart_nonneg (t : ℕ) (ω : Ω) : 0 ≤ snMart V η X t ω := by
  unfold snMart
  positivity

private theorem snMart_zero (hV : V.PosDef) (ω : Ω) : snMart V η X 0 ω = 1 := by
  have h0 : snGram V X 0 ω = V := ellipticalGram_zero V _
  simp [snMart, snQuad, h0, snSum_zero, div_self hV.det_pos.ne']

-- The one-step factor of the process.
private noncomputable def snStep (V : Matrix ι ι ℝ) (η : ℕ → Ω → ℝ) (X : ℕ → Ω → ι → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  let w := X (t + 1) ω ⬝ᵥ ((snGram V X t ω)⁻¹ *ᵥ X (t + 1) ω)
  let u := X (t + 1) ω ⬝ᵥ ((snGram V X t ω)⁻¹ *ᵥ snSum η X t ω)
  (√(1 + w))⁻¹ * Real.exp ((w * η (t + 1) ω ^ 2 + 2 * u * η (t + 1) ω - u ^ 2) / (2 * (1 + w)))

private theorem snMart_succ (hV : V.PosDef) (t : ℕ) (ω : Ω) :
    snMart V η X (t + 1) ω = snMart V η X t ω * snStep V η X t ω := by
  set G := snGram V X t ω with hG
  set w := X (t + 1) ω ⬝ᵥ (G⁻¹ *ᵥ X (t + 1) ω) with hw_def
  set u := X (t + 1) ω ⬝ᵥ (G⁻¹ *ᵥ snSum η X t ω) with hu_def
  have hGpos : G.PosDef := snGram_posDef hV t ω
  have hw : 0 ≤ w := inv_quadratic_nonneg hGpos _
  have hdet : (snGram V X (t + 1) ω).det = G.det * (1 + w) := by
    rw [snGram_succ, ← hG, Matrix.det_add_vecMulVec_of_isUnit_det _ _ _
      (isUnit_iff_ne_zero.mpr hGpos.det_pos.ne')]
  have hquad : snQuad V η X (t + 1) ω = snQuad V η X t ω +
      (w * η (t + 1) ω ^ 2 + 2 * u * η (t + 1) ω - u ^ 2) / (1 + w) := by
    simp only [snQuad]
    rw [snSum_succ, snGram_succ, ← hG, quadratic_add_vecMulVec hGpos]
  have hdetV : 0 < V.det := hV.det_pos
  have hdetG : 0 < G.det := hGpos.det_pos
  simp only [snMart, snStep]
  rw [hdet, hquad, ← hG, ← hw_def, ← hu_def]
  have hsq : √(V.det / (G.det * (1 + w))) = √(V.det / G.det) * (√(1 + w))⁻¹ := by
    rw [← div_div, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 1 + w), div_eq_mul_inv]
  rw [hsq, add_div, Real.exp_add]
  have hw1 : (1 + w) ≠ 0 := by positivity
  rw [show (w * η (t + 1) ω ^ 2 + 2 * u * η (t + 1) ω - u ^ 2) / (1 + w) / 2 =
      (w * η (t + 1) ω ^ 2 + 2 * u * η (t + 1) ω - u ^ 2) / (2 * (1 + w)) by
    field_simp]
  ring

end Supermartingale

section Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} {m0 : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {𝓕 : Filtration ℕ m0}
  {V : Matrix ι ι ℝ} {η : ℕ → Ω → ℝ} {X : ℕ → Ω → ι → ℝ}

private theorem measurable_snGram (hX : ∀ t, Measurable[𝓕 t] (X (t + 1))) (t : ℕ) :
    Measurable[𝓕 t] (snGram V X t) :=
  measurable_ellipticalGram (mΩ := 𝓕 t) V fun k hk ↦ (hX k).mono (𝓕.mono hk.le) le_rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_snSum [Finite ι] (hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1)))
    (hX : ∀ t, Measurable[𝓕 t] (X (t + 1))) (t : ℕ) :
    Measurable[𝓕 t] (snSum η X t) := by
  refine measurable_noiseSum (mΩ := 𝓕 t) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · obtain ⟨hs1, hst⟩ := Finset.mem_Icc.1 hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact (hη s').mono (𝓕.mono hst) le_rfl
  · obtain ⟨hs1, hst⟩ := Finset.mem_Icc.1 hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact (hX s').mono (𝓕.mono (by omega)) le_rfl

private theorem measurable_snMart (hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1)))
    (hX : ∀ t, Measurable[𝓕 t] (X (t + 1))) (t : ℕ) :
    Measurable[𝓕 t] (snMart V η X t) := by
  have hG := measurable_snGram (V := V) hX t
  have hS := measurable_snSum hη hX t
  have hQ : Measurable[𝓕 t] (snQuad V η X t) :=
    measurable_dotProduct_inv_mulVec (mΩ := 𝓕 t) hG hS hS
  have hD : Measurable[𝓕 t] fun ω ↦ (snGram V X t ω).det := measurable_det.comp hG
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.div hD)).mul
    (Real.measurable_exp.comp (hQ.div_const 2))

/- One step of the supermartingale property: for an event `B` of `𝓕_t`,
`∫⁻_B M_{t+1} ≤ ∫⁻_B M_t`. -/
private theorem setLIntegral_snMart_succ_le (hV : V.PosDef)
    (hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1))) (hX : ∀ t, Measurable[𝓕 t] (X (t + 1)))
    (hint : ∀ t, ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η (t + 1) ω)) μ)
    (hsub : ∀ t, ∀ α : ℝ, ∀ B, MeasurableSet[𝓕 t] B →
      ∫ ω in B, Real.exp (α * η (t + 1) ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B)
    (t : ℕ) {B : Set Ω} (hB : MeasurableSet[𝓕 t] B) :
    ∫⁻ ω in B, ENNReal.ofReal (snMart V η X (t + 1) ω) ∂μ ≤
      ∫⁻ ω in B, ENNReal.ofReal (snMart V η X t ω) ∂μ := by
  have hle : 𝓕 t ≤ m0 := 𝓕.le t
  have hG := measurable_snGram (V := V) hX t
  have hS := measurable_snSum hη hX t
  set w : Ω → ℝ := fun ω ↦ X (t + 1) ω ⬝ᵥ ((snGram V X t ω)⁻¹ *ᵥ X (t + 1) ω) with hw_def
  set u : Ω → ℝ := fun ω ↦ X (t + 1) ω ⬝ᵥ ((snGram V X t ω)⁻¹ *ᵥ snSum η X t ω) with hu_def
  have hw : Measurable[𝓕 t] w := measurable_dotProduct_inv_mulVec (mΩ := 𝓕 t) hG (hX t) (hX t)
  have hu : Measurable[𝓕 t] u := measurable_dotProduct_inv_mulVec (mΩ := 𝓕 t) hG (hX t) hS
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω ↦ inv_quadratic_nonneg (snGram_posDef hV t ω) _
  have hηm : Measurable (η (t + 1)) := (hη t).mono (𝓕.le (t + 1)) le_rfl
  set Z : Ω → ℝ≥0∞ := B.indicator fun ω ↦ ENNReal.ofReal (snMart V η X t ω) with hZ_def
  have hZ : Measurable[𝓕 t] Z :=
    (ENNReal.measurable_ofReal.comp (measurable_snMart hη hX t)).indicator hB
  have hZm : Measurable Z := hZ.mono hle le_rfl
  set F : Ω → ℝ → ℝ≥0∞ := fun ω z ↦ ENNReal.ofReal (Real.exp
    ((u ω + √(w ω) * z) * η (t + 1) ω - (u ω + √(w ω) * z) ^ 2 / 2)) with hF_def
  have hwm : Measurable w := hw.mono hle le_rfl
  have hum : Measurable u := hu.mono hle le_rfl
  have hFm : Measurable (Function.uncurry fun ω z ↦ Z ω * F ω z) := by
    have h1 : Measurable fun p : Ω × ℝ ↦ u p.1 + √(w p.1) * p.2 :=
      (hum.comp measurable_fst).add
        ((Real.continuous_sqrt.measurable.comp (hwm.comp measurable_fst)).mul measurable_snd)
    exact (hZm.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((h1.mul (hηm.comp measurable_fst)).sub
        ((h1.pow_const 2).div_const 2))))
  have hstep : ∀ ω, ENNReal.ofReal (snStep V η X t ω) = ∫⁻ z, F ω z ∂(gaussianReal 0 1) :=
    fun ω ↦ (lintegral_gaussianReal_exp_mix (u ω) (w ω) (η (t + 1) ω) (hw0 ω)).symm
  have h1 : ∫⁻ ω in B, ENNReal.ofReal (snMart V η X (t + 1) ω) ∂μ =
      ∫⁻ ω, Z ω * ENNReal.ofReal (snStep V η X t ω) ∂μ := by
    rw [← lintegral_indicator (hle B hB)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ B
    · simp only [hZ_def, Set.indicator_of_mem hω, snMart_succ hV,
        ENNReal.ofReal_mul (snMart_nonneg t ω)]
    · simp [hZ_def, Set.indicator_of_notMem hω]
  rw [h1, ← lintegral_indicator (hle B hB)]
  calc ∫⁻ ω, Z ω * ENNReal.ofReal (snStep V η X t ω) ∂μ
      = ∫⁻ ω, ∫⁻ z, Z ω * F ω z ∂(gaussianReal 0 1) ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        have hFz : Measurable (F ω) := by
          have h1 : Measurable fun z : ℝ ↦ u ω + √(w ω) * z := measurable_const.add
            (measurable_const.mul measurable_id)
          exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            ((h1.mul_const _).sub ((h1.pow_const 2).div_const 2)))
        rw [hstep, lintegral_const_mul _ hFz]
    _ = ∫⁻ z, ∫⁻ ω, Z ω * F ω z ∂μ ∂(gaussianReal 0 1) :=
        lintegral_lintegral_swap hFm.aemeasurable
    _ ≤ ∫⁻ _z, ∫⁻ ω, Z ω ∂μ ∂(gaussianReal 0 1) := by
        refine lintegral_mono fun z ↦ ?_
        have hΛ : Measurable[𝓕 t] fun ω ↦ u ω + √(w ω) * z :=
          hu.add ((Real.continuous_sqrt.measurable.comp hw).mul_const z)
        exact lintegral_mul_exp_le_of_setIntegral hle hηm (hint t) (hsub t) hΛ hZ
    _ = ∫⁻ ω, Z ω ∂μ := by rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ ω, B.indicator (fun ω ↦ ENNReal.ofReal (snMart V η X t ω)) ω ∂μ := rfl

private theorem lintegral_snMart_le_one (hV : V.PosDef)
    (hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1))) (hX : ∀ t, Measurable[𝓕 t] (X (t + 1)))
    (hint : ∀ t, ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η (t + 1) ω)) μ)
    (hsub : ∀ t, ∀ α : ℝ, ∀ B, MeasurableSet[𝓕 t] B →
      ∫ ω in B, Real.exp (α * η (t + 1) ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B) :
    ∀ t, ∫⁻ ω, ENNReal.ofReal (snMart V η X t ω) ∂μ ≤ 1 := by
  intro t
  induction t with
  | zero => simp [snMart_zero hV]
  | succ t ih =>
    have h := setLIntegral_snMart_succ_le hV hη hX hint hsub t (MeasurableSet.univ (m := 𝓕 t))
    simp only [Measure.restrict_univ] at h
    exact h.trans ih

private theorem supermartingale_snMart (hV : V.PosDef)
    (hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1))) (hX : ∀ t, Measurable[𝓕 t] (X (t + 1)))
    (hint : ∀ t, ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η (t + 1) ω)) μ)
    (hsub : ∀ t, ∀ α : ℝ, ∀ B, MeasurableSet[𝓕 t] B →
      ∫ ω in B, Real.exp (α * η (t + 1) ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B) :
    Supermartingale (snMart V η X) 𝓕 μ := by
  have hmeas : ∀ t, Measurable (snMart V η X t) := fun t ↦
    (measurable_snMart hη hX t).mono (𝓕.le t) le_rfl
  have hnn : ∀ t, 0 ≤ᵐ[μ] snMart V η X t := fun t ↦ ae_of_all _ (snMart_nonneg t)
  have hint' : ∀ t, Integrable (snMart V η X t) μ := fun t ↦
    ⟨(hmeas t).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hnn t)).2
      ((lintegral_snMart_le_one hV hη hX hint hsub t).trans_lt ENNReal.one_lt_top)⟩
  refine supermartingale_of_setIntegral_succ_le
    (fun t ↦ (measurable_snMart hη hX t).stronglyMeasurable) hint' fun t B hB ↦ ?_
  have hBm : MeasurableSet B := 𝓕.le t B hB
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hnn (t + 1)))
      (hmeas (t + 1)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hnn t)) (hmeas t).aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ (setLIntegral_snMart_succ_le hV hη hX hint hsub t hB)
  exact ((setLIntegral_le_lintegral B _).trans
    (lintegral_snMart_le_one hV hη hX hint hsub t)).trans_lt ENNReal.one_lt_top |>.ne

-- On the event, the process reaches `1 / δ`.
private theorem le_snMart_of_le (hV : V.PosDef) {δ : ℝ} (hδ : 0 < δ) {t : ℕ} {ω : Ω}
    (h : 2 * Real.log (1 / δ) + Real.log ((snGram V X t ω).det / V.det) ≤ snQuad V η X t ω) :
    1 / δ ≤ snMart V η X t ω := by
  have hG : 0 < (snGram V X t ω).det := (snGram_posDef hV t ω).det_pos
  have hV0 : 0 < V.det := hV.det_pos
  have hsqrt : √(V.det / (snGram V X t ω).det) =
      Real.exp (-(Real.log ((snGram V X t ω).det / V.det)) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), ← Real.log_inv, inv_div]
    ring_nf
  unfold snMart
  rw [hsqrt, ← Real.exp_add, ← Real.exp_log (by positivity : (0 : ℝ) < 1 / δ)]
  exact Real.exp_le_exp.2 (by linarith)

/- The self-normalized bound for conditionally 1-sub-Gaussian noise `η_t`, with the noise condition
written through integrals over the events of `𝓕_{t-1}`, and `𝓕_{t-1}`-measurable vectors `X_t`:
the probability that `S_tᵀ V̄_t⁻¹ S_t ≥ 2 log(1/δ) + log(det V̄_t / det V)` for some `t` is at most
`δ`. -/
theorem measureReal_exists_le_quadratic_le (hV : V.PosDef)
    (hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1))) (hX : ∀ t, Measurable[𝓕 t] (X (t + 1)))
    (hint : ∀ t, ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η (t + 1) ω)) μ)
    (hsub : ∀ t, ∀ α : ℝ, ∀ B, MeasurableSet[𝓕 t] B →
      ∫ ω in B, Real.exp (α * η (t + 1) ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ∃ t, 2 * Real.log (1 / δ) +
        Real.log ((ellipticalGram V (fun k ↦ X (k + 1) ω) t).det / V.det) ≤
      (∑ s ∈ Finset.Icc 1 t, η s ω • X s ω) ⬝ᵥ ((ellipticalGram V (fun k ↦ X (k + 1) ω) t)⁻¹ *ᵥ
        ∑ s ∈ Finset.Icc 1 t, η s ω • X s ω)} ≤ δ := by
  have hsup := supermartingale_snMart hV hη hX hint hsub
  have hville := hsup.ville_maximal_ineq (fun t ω ↦ snMart_nonneg t ω) (one_div_pos.2 hδ)
  have h0 : ∫ ω, snMart V η X 0 ω ∂μ = 1 := by simp [snMart_zero hV]
  rw [h0] at hville
  have hsubset : {ω | ∃ t, 2 * Real.log (1 / δ) +
        Real.log ((ellipticalGram V (fun k ↦ X (k + 1) ω) t).det / V.det) ≤
      (∑ s ∈ Finset.Icc 1 t, η s ω • X s ω) ⬝ᵥ ((ellipticalGram V (fun k ↦ X (k + 1) ω) t)⁻¹ *ᵥ
        ∑ s ∈ Finset.Icc 1 t, η s ω • X s ω)} ⊆ {ω | ∃ n, 1 / δ ≤ snMart V η X n ω} := by
    rintro ω ⟨t, ht⟩
    exact ⟨t, le_snMart_of_le hV hδ ht⟩
  calc _ ≤ μ.real {ω | ∃ n, 1 / δ ≤ snMart V η X n ω} := measureReal_mono hsubset
    _ ≤ δ := by
      have h2 := hville
      rw [one_div, inv_mul_le_iff₀ hδ, mul_one] at h2
      simpa only [one_div] using h2

/-- **Self-normalized bound for vector-valued martingales.** Let $(\mathcal{F}_t)_{t \ge 0}$ be
a filtration on a probability space and let $R \ge 0$. Let $\eta_1, \eta_2, \ldots$ be real random
variables, with $\eta_t$ $\mathcal{F}_t$-measurable and conditionally $R$-sub-Gaussian: for every
$t \ge 1$ and $\lambda \in \mathbb{R}$, the function $e^{\lambda \eta_t}$ is integrable and
$\mathbb{E}[e^{\lambda \eta_t} \mid \mathcal{F}_{t-1}] \le \exp(\lambda^2 R^2 / 2)$ almost
surely. Let $X_1, X_2, \ldots$ be random vectors of $\mathbb{R}^d$, with $X_t$
$\mathcal{F}_{t-1}$-measurable, let $V$ be a positive definite $d \times d$ matrix, and for
$t \ge 0$ let

$$\bar V_t = V + \sum_{s=1}^t X_s X_s^{\mathsf T}, \qquad S_t = \sum_{s=1}^t \eta_s X_s.$$

Then for every $\delta > 0$, with probability at least $1 - \delta$, for all $t \ge 0$
simultaneously,

$$S_t^{\mathsf T} \bar V_t^{-1} S_t \le
  2 R^2 \log\Big(\frac{\det(\bar V_t)^{1/2} \det(V)^{-1/2}}{\delta}\Big),$$

where $\log$ is the real logarithm. The probability is that of the set of outcomes at which the
inequality holds for every $t$.

Source's version: the source states the noise condition through the conditional expectation alone;
here the integrability of $e^{\lambda \eta_t}$ is part of the hypothesis.

Source: Y. Abbasi-Yadkori, D. Pál and Cs. Szepesvári, *Improved Algorithms for Linear Stochastic
Bandits*, Advances in Neural Information Processing Systems 24 (NIPS 2011), Section 3, Theorem 1
(p. 4).
<https://proceedings.neurips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf>
-/
theorem self_normalized_bound (𝓕 : Filtration ℕ m0) {R : ℝ} (hR : 0 ≤ R) (hV : V.PosDef)
    (hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1))) (hX : ∀ t, Measurable[𝓕 t] (X (t + 1)))
    (hsg : ∀ t, ∀ l : ℝ, Integrable (fun ω ↦ Real.exp (l * η (t + 1) ω)) μ ∧
      μ[fun ω ↦ Real.exp (l * η (t + 1) ω) | 𝓕 t] ≤ᵐ[μ] fun _ ↦ Real.exp (l ^ 2 * R ^ 2 / 2))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ t, (∑ s ∈ Finset.Icc 1 t, η s ω • X s ω) ⬝ᵥ
        ((ellipticalGram V (fun k ↦ X (k + 1) ω) t)⁻¹ *ᵥ ∑ s ∈ Finset.Icc 1 t, η s ω • X s ω) ≤
      2 * R ^ 2 * Real.log (√(ellipticalGram V (fun k ↦ X (k + 1) ω) t).det *
        (√V.det)⁻¹ / δ)} := by
  set E := {ω | ∀ t, (∑ s ∈ Finset.Icc 1 t, η s ω • X s ω) ⬝ᵥ
        ((ellipticalGram V (fun k ↦ X (k + 1) ω) t)⁻¹ *ᵥ ∑ s ∈ Finset.Icc 1 t, η s ω • X s ω) ≤
      2 * R ^ 2 * Real.log (√(ellipticalGram V (fun k ↦ X (k + 1) ω) t).det *
        (√V.det)⁻¹ / δ)} with hE
  -- `μ.real E ≥ 1 - μ.real Eᶜ`, without measurability of `E`.
  have hcompl : 1 ≤ μ.real E + μ.real Eᶜ := by
    have h := measure_univ_le_add_compl (μ := μ) E
    rw [measure_univ] at h
    have h' := ENNReal.toReal_mono (by finiteness) h
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
  rcases hR.eq_or_lt with hR0 | hRpos
  · -- `R = 0`: the noise vanishes almost surely, and so does every `S_t`.
    subst hR0
    have hzero : ∀ t, η (t + 1) =ᵐ[μ] 0 := by
      intro t
      refine HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero ⟨fun l ↦ (hsg t l).1, ?_⟩
      intro l
      have hle : 𝓕 t ≤ m0 := 𝓕.le t
      rw [mgf, ← integral_condExp hle]
      calc ∫ ω, (μ[fun ω ↦ Real.exp (l * η (t + 1) ω) | 𝓕 t]) ω ∂μ
          ≤ ∫ _ω, Real.exp (l ^ 2 * 0 ^ 2 / 2) ∂μ :=
            integral_mono_ae integrable_condExp (integrable_const _) (hsg t l).2
        _ = Real.exp ((0 : NNReal) * l ^ 2 / 2) := by simp
    have hall : ∀ᵐ ω ∂μ, ∀ t, η (t + 1) ω = 0 :=
      ae_all_iff.2 fun t ↦ (hzero t).mono fun ω h ↦ h
    have hEae : ∀ᵐ ω ∂μ, ω ∈ E := by
      filter_upwards [hall] with ω hω
      intro t
      have hS : ∑ s ∈ Finset.Icc 1 t, η s ω • X s ω = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := (Finset.mem_Icc.1 hs).1; omega⟩
        rw [hω s', zero_smul]
      rw [hS]
      simp
    have h0 : μ.real Eᶜ = 0 := by
      rw [measureReal_def, show Eᶜ = {ω | ¬ ω ∈ E} from rfl, ae_iff.1 hEae, ENNReal.toReal_zero]
    linarith
  · -- `R > 0`: rescale the noise by `R`.
    set η' : ℕ → Ω → ℝ := fun t ω ↦ η t ω / R with hη'
    have hη'm : ∀ t, Measurable[𝓕 (t + 1)] (η' (t + 1)) := fun t ↦ (hη t).div_const R
    have hint' : ∀ t, ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η' (t + 1) ω)) μ := by
      intro t α
      refine ((hsg t (α / R)).1).congr (ae_of_all _ fun ω ↦ ?_)
      simp only [hη']
      ring_nf
    have hsub' : ∀ t, ∀ α : ℝ, ∀ B, MeasurableSet[𝓕 t] B →
        ∫ ω in B, Real.exp (α * η' (t + 1) ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B := by
      intro t α B hB
      have hle : 𝓕 t ≤ m0 := 𝓕.le t
      have heq : (fun ω ↦ Real.exp (α * η' (t + 1) ω)) =
          fun ω ↦ Real.exp (α / R * η (t + 1) ω) := by
        funext ω
        simp only [hη']
        ring_nf
      rw [heq, ← setIntegral_condExp hle (hsg t (α / R)).1 hB]
      calc ∫ ω in B, (μ[fun ω ↦ Real.exp (α / R * η (t + 1) ω) | 𝓕 t]) ω ∂μ
          ≤ ∫ _ω in B, Real.exp ((α / R) ^ 2 * R ^ 2 / 2) ∂μ :=
            setIntegral_mono_ae_restrict integrable_condExp.integrableOn
              (integrable_const _).integrableOn (ae_restrict_of_ae (hsg t (α / R)).2)
        _ = Real.exp (α ^ 2 / 2) * μ.real B := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          congr 2
          field_simp
    have hcore := measureReal_exists_le_quadratic_le (𝓕 := 𝓕) hV hη'm hX hint' hsub' hδ
    have hsubset : Eᶜ ⊆ {ω | ∃ t, 2 * Real.log (1 / δ) +
          Real.log ((ellipticalGram V (fun k ↦ X (k + 1) ω) t).det / V.det) ≤
        (∑ s ∈ Finset.Icc 1 t, η' s ω • X s ω) ⬝ᵥ
          ((ellipticalGram V (fun k ↦ X (k + 1) ω) t)⁻¹ *ᵥ
            ∑ s ∈ Finset.Icc 1 t, η' s ω • X s ω)} := by
      intro ω hω
      simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨t, ht⟩ := hω
      refine ⟨t, ?_⟩
      set G := ellipticalGram V (fun k ↦ X (k + 1) ω) t
      have hGpos : 0 < G.det := (ellipticalGram_posDef hV _ t).det_pos
      have hV0 : 0 < V.det := hV.det_pos
      have hS' : ∑ s ∈ Finset.Icc 1 t, η' s ω • X s ω =
          R⁻¹ • ∑ s ∈ Finset.Icc 1 t, η s ω • X s ω := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [hη', smul_smul]
        ring_nf
      rw [hS', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hlog : Real.log (√G.det * (√V.det)⁻¹ / δ) =
          (Real.log (G.det / V.det) + 2 * Real.log (1 / δ)) / 2 := by
        rw [Real.log_div (by positivity) hδ.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_inv, Real.log_sqrt hGpos.le, Real.log_sqrt hV0.le,
          Real.log_div hGpos.ne' hV0.ne', one_div, Real.log_inv]
        ring
      rw [hlog] at ht
      have hR2 : 0 < R ^ 2 := by positivity
      rw [← mul_assoc, ← sq, inv_pow]
      rw [show 2 * R ^ 2 * ((Real.log (G.det / V.det) + 2 * Real.log (1 / δ)) / 2) =
        R ^ 2 * (Real.log (G.det / V.det) + 2 * Real.log (1 / δ)) by ring] at ht
      rw [le_inv_mul_iff₀ hR2]
      linarith
    have h2 : μ.real Eᶜ ≤ δ := (measureReal_mono hsubset).trans hcore
    linarith

end Filtration

end Cslib.MachineLearning.LinearBandit
