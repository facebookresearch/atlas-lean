/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLMSample

/-!
# Tests for random samples from the confounded GLM

The true natural parameters of a one-sample, one-gene example, and the sub-Gaussian condition:
a constant zero vector satisfies it for every `ν > 0`, while the constant vector `1` does not
satisfy it with `ν = 1`, since `E[exp(1)] = e > 2`.

A non-degenerate joint witness with `n = p = d = r = 1`: a fair sign `w = ±1`, the intercept
`x = 1`, direct effect `B = 1/2`, loading `Γ = 1`, `D = 0` and, given the sign, a response drawn
from the unit-variance Gaussian family with natural parameter `θ* = 1/2 + w`. This sample satisfies
`IsConfoundedSample` and Assumptions 1–3 together, with `C = 2`, `ν = 2`, `s = 1` and `ι = 1`.
-/

@[expose] public section

open Matrix MeasureTheory MathlibExt.Probability

namespace DomainsTest.Biology.Omics.ConfoundedGLMSample

open Domains.Biology.Omics.ConfoundedGLM

/-- One sample, one gene, one covariate and one confounder with `x = 1`, `w = 2`, `B = 1`,
`Γ = 3` and `D = 1`: the confounder is `z = D x + w = 3` and `θ* = B x + Γ z = 10`. -/
example :
    trueNaturalParam (fun _ : Unit => !![(1 : ℝ)]) (fun _ => !![2]) !![1] !![3] !![1] () =
      !![10] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [trueNaturalParam, naturalParamMatrix, Matrix.mul_apply, Function.swap, vecHead]

/-- The same natural parameters in terms of the confounder `z = 3`. -/
example :
    trueNaturalParam (fun _ : Unit => !![(1 : ℝ)]) (fun _ => !![2]) !![1] !![3] !![1] () =
      naturalParamMatrix !![1] !![1] !![3] !![3] := by
  rw [trueNaturalParam_eq]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [naturalParamMatrix, Matrix.mul_apply, Function.swap, vecHead]

/-- The zero vector is `ν`-sub-Gaussian for every `ν > 0`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ} {ν : ℝ} (hν : 0 < ν) :
    IsSubGaussianVector μ (fun _ => (0 : Fin k → ℝ)) ν := by
  refine ⟨hν, fun u _ => ?_⟩
  simp

/-- The constant vector `1` is not `1`-sub-Gaussian: `E[exp(1)] = e > 2`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ IsSubGaussianVector μ (fun _ => (![1] : Fin 1 → ℝ)) 1 := by
  rintro ⟨-, h⟩
  have h1 := h ![1] (by simp)
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, mul_one, one_pow, div_one,
    lintegral_const, measure_univ] at h1
  have h2 : Real.exp 1 ≤ 2 := by
    have := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp
      (by simpa using h1)
    exact this
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-! ### A sample satisfying the sampling model and Assumptions 1–3 -/

section JointWitness

open ProbabilityTheory
open scoped ENNReal

/-- A fair sign: `1` for `true` and `-1` for `false`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

/-- The `1 × 1` latent factor matrix `(sgn b)`. -/
def wmat (b : Bool) : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ => sgn b

theorem wmat_injective : Function.Injective wmat := by
  intro a b h
  have h00 := congrFun (congrFun h 0) 0
  cases a <;> cases b <;> first | rfl | norm_num [wmat, sgn] at h00

/-- The fair law on the sign. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, ENNReal.inv_two_add_inv_two]⟩

theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

theorem integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The natural parameter `θ* = 1/2 + w` given the sign. -/
noncomputable def θs (b : Bool) : ℝ := 1 / 2 + sgn b

instance (θ : ℝ) : IsProbabilityMeasure ((gaussianFamily 1 one_ne_zero).law θ) :=
  (gaussianFamily 1 one_ne_zero).isProbabilityMeasure_law (Set.mem_univ θ)

/-- The law of the response matrix given the sign: the unit-variance Gaussian family at `θs b`. -/
noncomputable def respKernel : Kernel Bool (Fin 1 → Fin 1 → ℝ) :=
  Kernel.ofFunOfCountable fun b =>
    Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 =>
      (gaussianFamily 1 one_ne_zero).law (θs b)

instance : IsMarkovKernel respKernel :=
  ⟨fun b => by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin 1 =>
      Measure.pi fun _ : Fin 1 => (gaussianFamily 1 one_ne_zero).law (θs b))
    infer_instance⟩

/-- Sample space: the sign and the response matrix. -/
abbrev Ωs := Bool × (Fin 1 → Fin 1 → ℝ)

/-- The joint law: a fair sign, then the response given it. -/
noncomputable def μs : Measure Ωs := coin.compProd respKernel

instance : IsProbabilityMeasure μs :=
  inferInstanceAs (IsProbabilityMeasure (coin.compProd respKernel))

/-- The design: the intercept `x = 1`. -/
def Xs (_ : Ωs) : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- The latent factor: the sign. -/
def Ws (ω : Ωs) : Matrix (Fin 1) (Fin 1) ℝ := wmat ω.1

/-- The response. -/
def Ys (ω : Ωs) : Fin 1 → Fin 1 → ℝ := ω.2

/-- The direct effect `B = 1/2`. -/
noncomputable def Bs : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ => 1 / 2

theorem measurable_Ws : Measurable Ws := (measurable_of_countable wmat).comp measurable_fst

theorem trueNaturalParam_s (ω : Ωs) (i j : Fin 1) :
    trueNaturalParam Xs Ws Bs 1 0 ω i j = θs ω.1 := by
  fin_cases i
  fin_cases j
  simp [trueNaturalParam, naturalParamMatrix, Xs, Ws, Bs, wmat, θs]

theorem two_inv_inv_mul (k : ℝ≥0∞) : (2⁻¹ : ℝ≥0∞)⁻¹ * (k * 2⁻¹) = k := by
  rw [inv_inv, mul_comm k, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul]

/-- Given the sign, the regular conditional distribution of the response is `respKernel`. -/
theorem condDistrib_s (ω : Ωs) :
    condDistrib Ys (fun ω => (Xs ω, Ws ω)) μs (Xs ω, Ws ω) = respKernel ω.1 := by
  have hV : Measurable fun ω : Ωs => (Xs ω, Ws ω) := measurable_const.prodMk measurable_Ws
  have hY : Measurable Ys := measurable_snd
  have hpre : (fun ω2 : Ωs => (Xs ω2, Ws ω2)) ⁻¹' {(Xs ω, Ws ω)} = {ω.1} ×ˢ Set.univ := by
    ext ω2
    simp [Xs, Ws, wmat_injective.eq_iff]
  have hmass : μs.map (fun ω => (Xs ω, Ws ω)) {(Xs ω, Ws ω)} = 2⁻¹ := by
    rw [Measure.map_apply hV (measurableSet_singleton _), hpre, μs,
      Measure.compProd_apply_prod (measurableSet_singleton _) MeasurableSet.univ,
      lintegral_singleton, measure_univ, one_mul, coin_singleton]
  ext s hs
  have hpre2 : (fun ω2 : Ωs => ((Xs ω2, Ws ω2), Ys ω2)) ⁻¹' ({(Xs ω, Ws ω)} ×ˢ s) =
      {ω.1} ×ˢ s := by
    ext ω2
    simp [Xs, Ws, Ys, wmat_injective.eq_iff]
  rw [condDistrib_apply_of_ne_zero hV hY _ (by rw [hmass]; norm_num) s, hmass,
    Measure.map_apply (hV.prodMk hY) ((measurableSet_singleton _).prod hs), hpre2, μs,
    Measure.compProd_apply_prod (measurableSet_singleton _) hs, lintegral_singleton,
    coin_singleton, two_inv_inv_mul]

theorem integral_fst_s (f : Bool → ℝ) : ∫ ω, f ω.1 ∂μs = (f true + f false) / 2 := by
  have h : μs.map Prod.fst = coin := Measure.fst_compProd coin respKernel
  rw [← integral_map measurable_fst.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    h, integral_coin]

theorem exp_quarter_le_two : Real.exp (1 / 4) ≤ 2 := by
  have h1 : 1 - 1 / 4 ≤ Real.exp (-(1 / 4)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have h2 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by rw [← Real.exp_add]; norm_num
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 4 : ℝ)).le
  rw [h2] at h3
  linarith

/-- A random `1`-vector with `x² = 1` everywhere is `2`-sub-Gaussian: `E[exp(x² / 4)] ≤ 2`. -/
theorem isSubGaussianVector_of_sq_eq_one {x : Ωs → Fin 1 → ℝ} (hx : ∀ ω, x ω 0 ^ 2 = 1) :
    IsSubGaussianVector μs x 2 := by
  refine ⟨by norm_num, fun u hu => ?_⟩
  have hu0 : u 0 ^ 2 = 1 := by simpa [Fin.sum_univ_one] using hu
  have hc : ∀ ω, (∑ a, u a * x ω a) ^ 2 / 2 ^ 2 = 1 / 4 := fun ω => by
    rw [Fin.sum_univ_one, mul_pow, hu0, hx]
    norm_num
  simp only [hc, lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal (Real.exp (1 / 4)) ≤ ENNReal.ofReal 2 :=
        ENNReal.ofReal_le_ofReal exp_quarter_le_two
    _ = 2 := ENNReal.ofReal_ofNat 2

theorem sortedEigenvalue_one_fin_one :
    sortedEigenvalue (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 := by
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := isHermitian_one
  have hspec : ∀ j, hS.eigenvalues j = 1 := fun j => by
    have h := hS.eigenvalues_mem_spectrum_real j
    rwa [spectrum.one_eq, Set.mem_singleton_iff] at h
  unfold sortedEigenvalue
  split_ifs with h
  · have := hspec
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))) ⟨1 - 1, by simp⟩)
    simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at this
    exact this
  · exact absurd ⟨hS, le_rfl, by simp⟩ h

theorem isConfoundedSample_s :
    IsConfoundedSample (gaussianFamily 1 one_ne_zero) μs Xs Ws Ys Bs 1 0 := by
  refine ⟨measurable_const, measurable_Ws, measurable_snd, ?_, fun i i2 => ?_, fun i a b => ?_, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases Finset.subset_singleton_iff.mp
        (fun i _ => Finset.mem_singleton.mpr (Subsingleton.elim i 0) : S ⊆ {0}) with rfl | rfl <;>
      simp
  · obtain rfl := Subsingleton.elim i i2
    exact IdentDistrib.refl
      ((measurable_of_countable fun b : Bool => ((1 : Matrix (Fin 1) (Fin 1) ℝ) i, wmat b i)).comp
        measurable_fst).aemeasurable
  · fin_cases i
    fin_cases a
    fin_cases b
    simp only [Xs, Ws, wmat, of_apply, Matrix.one_apply_eq, one_mul]
    rw [integral_fst_s sgn]
    norm_num [sgn]
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [condDistrib_s]
    simp_rw [trueNaturalParam_s]
    rfl

theorem assumption1_s : Assumption1 (gaussianFamily 1 one_ne_zero) 2 1 μs Xs Ws Bs 1 0 1 := by
  have hall : ∀ ω : Ωs, ∀ i j,
      trueNaturalParam Xs Ws Bs 1 0 ω i j ∈ boundedDomain (gaussianFamily 1 one_ne_zero) 2 := by
    intro ω i j
    rw [trueNaturalParam_s, boundedDomain_eq_Icc_of_domain_eq_univ rfl]
    rcases ω with ⟨b, y⟩
    cases b <;> norm_num [θs, sgn]
  have hset : {ω : Ωs | ∀ i j,
      trueNaturalParam Xs Ws Bs 1 0 ω i j ∈ boundedDomain (gaussianFamily 1 one_ne_zero) 2} =
      Set.univ := Set.eq_univ_of_forall hall
  refine ⟨?_, le_rfl, le_rfl, fun l => (Finset.card_filter_le _ _).trans (by simp), fun j => ?_⟩
  · rw [hset]
    simp
  · have h : ∑ l, Bs j l ^ 2 = (1 / 2) ^ 2 := by simp [Bs]
    rw [h, Real.sqrt_sq (by norm_num)]
    norm_num

theorem assumption2_s : Assumption2 μs Xs 2 2 1 := by
  refine ⟨fun i => isSubGaussianVector_of_sq_eq_one fun ω => ?_, fun i a b => ?_, ?_, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [Xs]
  · fin_cases i
    fin_cases a
    fin_cases b
    simp [Xs]
  · rw [sortedEigenvalue_one_fin_one]
    norm_num
  · rw [sortedEigenvalue_one_fin_one]
    norm_num

theorem assumption3_s : Assumption3 μs Ws (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 2 1 := by
  have hG : ((1 : ℕ) : ℝ)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) =
      1 := by simp
  refine ⟨fun i => isSubGaussianVector_of_sq_eq_one fun ω => ?_, fun i a => ?_, fun i a b => ?_,
    ?_, ?_, ?_, ?_, fun j => ?_⟩
  · fin_cases i
    simp [Ws, wmat, sq, sgn_mul_self]
  · fin_cases i
    fin_cases a
    simp only [Ws, wmat, of_apply]
    rw [integral_fst_s sgn]
    norm_num [sgn]
  · fin_cases i
    fin_cases a
    fin_cases b
    simp [Ws, wmat, sgn_mul_self]
  · rw [sortedEigenvalue_one_fin_one]
    norm_num
  · rw [sortedEigenvalue_one_fin_one]
    norm_num
  · rw [hG, sortedEigenvalue_one_fin_one]
    norm_num
  · rw [hG, sortedEigenvalue_one_fin_one]
    norm_num
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    simp

/-- The sampling model and Assumptions 1–3 hold together on this sample (`n = p = d = r = 1`,
`C = 2`, `ν = 2`, `s = 1`, `ι = 1`). -/
theorem sample_satisfies_assumptions :
    IsConfoundedSample (gaussianFamily 1 one_ne_zero) μs Xs Ws Ys Bs 1 0 ∧
      Assumption1 (gaussianFamily 1 one_ne_zero) 2 1 μs Xs Ws Bs 1 0 1 ∧
      Assumption2 μs Xs 2 2 1 ∧ Assumption3 μs Ws (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 2 1 :=
  ⟨isConfoundedSample_s, assumption1_s, assumption2_s, assumption3_s⟩

end JointWitness

end DomainsTest.Biology.Omics.ConfoundedGLMSample
