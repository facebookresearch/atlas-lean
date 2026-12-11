/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The exponential is not a tempered distribution, while $e^x\cos(e^x)$ is

If a tempered distribution $T$ agreed with $\varphi\mapsto\int e^x\varphi(x)\,dx$ on compactly
supported Schwartz functions, continuity would bound $|T\varphi|$ by finitely many Schwartz
seminorms. For the translates $\psi(\cdot-n)$ of a fixed bump these seminorms grow polynomially in
$n$, while $\int e^x\psi(x-n)\,dx=e^n\int e^y\psi(y)\,dy$ grows exponentially.

On the other hand $e^x\cos(e^x)$ is the derivative of the bounded function $\sin(e^x)$, which
defines a tempered distribution; its distributional derivative agrees with
$\varphi\mapsto\int e^x\cos(e^x)\varphi(x)\,dx$ on compactly supported functions by integration by
parts.
-/

public section

open MeasureTheory Filter Topology SchwartzMap
open scoped SchwartzMap

namespace ExpTemperedDistribution

/-- **The distributional derivative of $\sin(e^x)$ represents $e^x\cos(e^x)$.** There is a
tempered distribution $T$ on $\mathbb R$ with
$T(\varphi)=\int e^x\cos(e^x)\,\varphi(x)\,dx$ for every compactly supported Schwartz function
$\varphi$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 26.7, p. 413, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem exists_temperedDistribution_exp_mul_cos_exp :
    ∃ T : 𝓢'(ℝ, ℂ), ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      T φ = ∫ x, ((Real.exp x * Real.cos (Real.exp x) : ℝ) : ℂ) * φ x := by
  set s : ℝ → ℂ := fun x ↦ ((Real.sin (Real.exp x) : ℝ) : ℂ)
  have hs : Continuous s := by fun_prop
  have hsb : ∀ x, ‖s x‖ ≤ 1 := fun x ↦ by
    simp only [s, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hmem : MemLp s ⊤ volume :=
    memLp_top_of_bound hs.aestronglyMeasurable 1 (Eventually.of_forall hsb)
  refine ⟨TemperedDistribution.derivCLM ℂ (Lp.toTemperedDistribution (hmem.toLp s)),
    fun φ hφ ↦ ?_⟩
  rw [TemperedDistribution.derivCLM_apply_apply, Lp.toTemperedDistribution_apply]
  have hae : ∀ᵐ x ∂volume, (-SchwartzMap.derivCLM ℂ ℂ φ) x • (hmem.toLp s) x =
      -(deriv φ x * s x) := by
    filter_upwards [hmem.coeFn_toLp] with x hx
    simp [hx, SchwartzMap.derivCLM_apply, smul_eq_mul]
  rw [integral_congr_ae hae, integral_neg]
  -- integration by parts
  have hder : ∀ x, HasDerivAt s (((Real.exp x * Real.cos (Real.exp x) : ℝ) : ℂ)) x := by
    intro x
    have h := ((Real.hasDerivAt_exp x).sin)
    have := h.ofReal_comp
    simpa [s, mul_comm] using this
  have hφd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x ↦
    (φ.differentiableAt).hasDerivAt
  have hcs : HasCompactSupport (fun x ↦ φ x * ((Real.exp x * Real.cos (Real.exp x) : ℝ) : ℂ)) :=
    hφ.mul_right
  have h1 : Integrable (fun x ↦ φ x * ((Real.exp x * Real.cos (Real.exp x) : ℝ) : ℂ)) :=
    (φ.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hcs
  have h2 : Integrable (fun x ↦ deriv φ x * s x) := by
    have hi : Integrable (fun x ↦ deriv φ x) :=
      (SchwartzMap.derivCLM ℂ ℂ φ).integrable.congr (Eventually.of_forall fun x ↦ by
        simp [SchwartzMap.derivCLM_apply])
    exact hi.mul_bdd hs.aestronglyMeasurable (Eventually.of_forall hsb)
  have hz : Tendsto (fun x ↦ φ x * s x) (cocompact ℝ) (𝓝 0) :=
    (hφ.mul_right (f' := s)).is_zero_at_infty
  have hibp := integral_mul_deriv_eq_deriv_mul (u := φ) (v := s)
    (u' := fun x ↦ deriv φ x) (fun x _ ↦ hφd x) (fun x _ ↦ hder x) h1 h2
    (hz.mono_left atBot_le_cocompact) (hz.mono_left atTop_le_cocompact)
  rw [sub_zero, zero_sub] at hibp
  rw [← hibp]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- **The exponential is not a tempered distribution.** There is no tempered distribution $T$ on
$\mathbb R$ with $T(\varphi)=\int e^x\varphi(x)\,dx$ for every compactly supported Schwartz function
$\varphi$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 26.7, p. 413, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem not_exists_temperedDistribution_exp :
    ¬ ∃ T : 𝓢'(ℝ, ℂ), ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      T φ = ∫ x, ((Real.exp x : ℝ) : ℂ) * φ x := by
  rintro ⟨T, hT⟩
  -- continuity gives a bound by finitely many Schwartz seminorms
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := (normSeminorm ℂ ℂ).comp (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ)
  have hq : Continuous q := continuous_norm.comp T.continuous
  obtain ⟨S, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q hq
  -- a fixed bump and its translates
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbc : HasCompactSupport (fun x : ℝ ↦ ((b x : ℝ) : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let ψ : 𝓢(ℝ, ℂ) := hbc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hψ : ∀ x, ψ x = ((b x : ℝ) : ℂ) := fun x ↦ rfl
  set A : ℝ := ∫ y, Real.exp y * b y
  have hA : 0 < A := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      (Real.continuous_exp.mul b.continuous)
      ((Real.continuous_exp.mul b.continuous).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_left) (fun y ↦ mul_nonneg (Real.exp_pos y).le b.nonneg) ?_
    rw [b.one_of_mem_closedBall (by simp; norm_num)]; simp
  let φ : ℕ → 𝓢(ℝ, ℂ) := fun n ↦ compSubConstCLM ℂ (n : ℝ) ψ
  have hφ : ∀ n x, φ n x = ((b (x - n) : ℝ) : ℂ) := fun n x ↦ by simp [φ, hψ]
  -- the value of `T` grows like `eⁿ`
  have hval : ∀ n : ℕ, ‖T (φ n)‖ = Real.exp n * A := by
    intro n
    have hsupp : HasCompactSupport (φ n) := by
      have : (φ n : ℝ → ℂ) = fun x ↦ ψ (x - n) := funext fun x ↦ by simp [φ]
      rw [this]; exact hbc.comp_homeomorph (Homeomorph.subRight (n : ℝ))
    rw [hT _ hsupp]
    have : ∫ x, ((Real.exp x : ℝ) : ℂ) * φ n x = ((Real.exp n * A : ℝ) : ℂ) := by
      simp_rw [hφ, ← Complex.ofReal_mul]
      rw [integral_complex_ofReal]
      congr 1
      calc ∫ x, Real.exp x * b (x - n)
          = ∫ x, (fun y : ℝ ↦ Real.exp (y + n) * b y) (x - n) := by
            congr 1; ext x; simp only [sub_add_cancel]
        _ = ∫ y, Real.exp (y + n) * b y :=
            integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ Real.exp (y + n) * b y) (n : ℝ)
        _ = ∫ y, Real.exp n * (Real.exp y * b y) := by
            congr 1; ext y; rw [Real.exp_add]; ring
        _ = Real.exp n * A := integral_const_mul _ _
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- the seminorms grow polynomially
  set K := S.sup Prod.fst
  set B := ∑ i ∈ S, SchwartzMap.seminorm ℂ 0 i.2 ψ
  have hsem : ∀ n : ℕ, ∀ i ∈ S, schwartzSeminormFamily ℂ ℝ ℂ i (φ n) ≤ ((n : ℝ) + 1) ^ K * B := by
    intro n i hi
    have hB : SchwartzMap.seminorm ℂ 0 i.2 ψ ≤ B :=
      Finset.single_le_sum (f := fun j : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ 0 j.2 ψ)
        (fun _ _ ↦ apply_nonneg _ _) hi
    refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 (φ n) (by positivity) fun x ↦ ?_
    have hd : iteratedFDeriv ℝ i.2 (φ n) x = iteratedFDeriv ℝ i.2 ψ (x - n) := by
      have : (φ n : ℝ → ℂ) = fun x ↦ ψ (x - n) := funext fun x ↦ by simp [φ]
      rw [this, iteratedFDeriv_comp_sub]
    rw [hd]
    by_cases hx : x - n ∈ tsupport ψ
    · have h1 : tsupport ψ ⊆ Metric.closedBall 0 1 := by
        rw [show (ψ : ℝ → ℂ) = fun x ↦ ((b x : ℝ) : ℂ) from rfl]
        refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
        rw [b.tsupport_eq]
      have hxs : |x - n| ≤ 1 := by
        have := h1 hx
        rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      have hxn : ‖x‖ ≤ n + 1 := by
        rw [Real.norm_eq_abs, abs_le]
        obtain ⟨h1, h2⟩ := abs_le.mp hxs
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpow : ‖x‖ ^ i.1 ≤ ((n : ℝ) + 1) ^ K :=
        (pow_le_pow_left₀ (norm_nonneg x) hxn _).trans
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (Finset.le_sup (f := Prod.fst) hi))
      calc ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 ψ (x - n)‖
          ≤ ((n : ℝ) + 1) ^ K * SchwartzMap.seminorm ℂ 0 i.2 ψ :=
            mul_le_mul hpow (norm_iteratedFDeriv_le_seminorm ℂ ψ i.2 (x - n)) (norm_nonneg _)
              (by positivity)
        _ ≤ _ := by gcongr
    · have h0 : iteratedFDeriv ℝ i.2 ψ (x - n) = 0 :=
        Function.notMem_support.mp fun h ↦ hx (support_iteratedFDeriv_subset i.2 h)
      rw [h0, norm_zero, mul_zero]
      positivity
  -- exponential growth beats polynomial growth
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hbound : ∀ n : ℕ, Real.exp n * A ≤ C * (((n : ℝ) + 1) ^ K * B) := by
    intro n
    rw [← hval n]
    refine (hC (φ n)).trans ?_
    rw [smul_apply, NNReal.smul_def, smul_eq_mul]
    gcongr
    exact Seminorm.finset_sup_apply_le (by positivity) (hsem n)
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ K * Real.exp (-((n : ℝ) + 1))) atTop
      (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hε : 0 < A / (Real.exp 1 * (C * B + 1)) := by positivity
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hpos : 0 < Real.exp ((n : ℝ) + 1) := Real.exp_pos _
  have h1 : ((n : ℝ) + 1) ^ K * (C * B + 1) < A * Real.exp n := by
    have h2 := (mul_lt_mul_iff_of_pos_right hpos).mpr hn
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity), Real.exp_add, ← mul_assoc] at h2
    nlinarith [Real.exp_pos 1, Real.exp_pos (n : ℝ), pow_pos (by positivity : (0 : ℝ) < n + 1) K]
  have h3 := hbound n
  nlinarith [pow_pos (by positivity : (0 : ℝ) < n + 1) K, C.2]

end ExpTemperedDistribution
