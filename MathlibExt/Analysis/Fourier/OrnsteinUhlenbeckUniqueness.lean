/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Complex.OperatorNorm

open MeasureTheory Complex Real FourierTransform VectorFourier Laplacian
open scoped RealInnerProductSpace

/-!
# Uniqueness for the stationary Ornstein–Uhlenbeck equation

On a finite-dimensional real inner product space `V`, consider the stationary Ornstein–Uhlenbeck
(tether) equation for a function `u : V → ℝ`, with anchor `y : V` and a real coefficient `δ`:

`∇ · ((x - y) u + δ ∇u) = dim V · u + Du(x)(x - y) + δ Δu = 0`,

where `Δ` is Mathlib's Laplacian `InnerProductSpace.laplacian`. `eq_zero_of_ou_real` shows that a
`C²` solution such that `u`, `Du` and `D²u` decay like `(1 + ‖x‖)^(-(dim V + 2))` and `∫ u = 0`
vanishes identically. So two such solutions with the same mass coincide. The Fourier transform of a
solution satisfies a first-order equation along rays, which forces
`𝓕u(ξ) = 𝓕u(0) · exp(-2π²δ‖ξ‖² - 2πi⟪ξ, y⟫)`, and `𝓕u(0) = ∫ u`. Schwartz functions satisfy the
decay hypothesis.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.OrnsteinUhlenbeck

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

/-- Fourier transform of a directional derivative. -/
private lemma fourier_fderiv_apply {U : V → ℂ} (hU : Integrable U) (hd : Differentiable ℝ U)
    (hD : Integrable (fderiv ℝ U)) (h ξ : V) :
    𝓕 (fun x => fderiv ℝ U x h) ξ = (2 * π * I * ⟪ξ, h⟫) * 𝓕 U ξ := by
  rw [← Real.fourier_continuousLinearMap_apply hD, Real.fourier_fderiv hU hd hD]
  simp only [fourierSMulRight, smul_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply]
  simp only [neg_smul, Complex.real_smul, smul_eq_mul]
  rw [innerSL_apply_apply, real_inner_comm]
  ring

/-- The derivative of a Fourier transform, applied to a vector. -/
private lemma fderiv_fourier_apply {U : V → ℂ} (hU : Integrable U)
    (hU1 : Integrable fun x => ‖x‖ * ‖U x‖) (h ξ : V) :
    fderiv ℝ (𝓕 U) ξ h = -(2 * π * I) * 𝓕 (fun x => (⟪x, h⟫ : ℂ) * U x) ξ := by
  have hint : Integrable (fourierSMulRight (innerSL ℝ) U) := by
    refine Integrable.mono' ((hU1.const_mul (2 * π * ‖innerSL ℝ (E := V)‖))) ?_ ?_
    · exact hU.1.fourierSMulRight
    · filter_upwards with x
      have := norm_fourierSMulRight_le (innerSL ℝ (E := V)) U x
      linarith [this]
  rw [Real.fderiv_fourier hU hU1, Real.fourier_continuousLinearMap_apply hint,
    Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  congr 1
  ext x
  simp only [fourierSMulRight, smul_apply,
    ContinuousLinearMap.smulRight_apply, Circle.smul_def, smul_eq_mul,
    Complex.real_smul]
  rw [innerSL_apply_apply]
  ring

include b in
/-- Fourier transform of `x ↦ fderiv U x x`. -/
private lemma fourier_fderiv_self {U : V → ℂ} (hU : Integrable U)
    (hU1 : Integrable fun x => ‖x‖ * ‖U x‖) (hd : Differentiable ℝ U)
    (hD : Integrable (fderiv ℝ U)) (hD1 : Integrable fun x => ‖x‖ * ‖fderiv ℝ U x‖) (ξ : V) :
    𝓕 (fun x => fderiv ℝ U x x) ξ =
      -(Fintype.card ι : ℂ) * 𝓕 U ξ - fderiv ℝ (𝓕 U) ξ ξ := by
  -- the directional derivatives along the basis
  set g : ι → V → ℂ := fun i x => fderiv ℝ U x (b i) with hg
  have hgint : ∀ i, Integrable (g i) := fun i =>
    (ContinuousLinearMap.apply ℝ ℂ (b i)).integrable_comp hD
  have hgint1 : ∀ i, Integrable fun x => ‖x‖ * ‖g i x‖ := by
    intro i
    refine Integrable.mono' hD1 ?_ ?_
    · exact (continuous_norm.aestronglyMeasurable.mul (hgint i).1.norm)
    · filter_upwards with x
      rw [norm_mul, norm_norm, norm_norm]
      gcongr
      calc ‖g i x‖ ≤ ‖fderiv ℝ U x‖ * ‖b i‖ := (fderiv ℝ U x).le_opNorm _
        _ = ‖fderiv ℝ U x‖ := by rw [b.orthonormal.1 i, mul_one]
  have hdec : ∀ x, fderiv ℝ U x x = ∑ i, (⟪x, b i⟫ : ℂ) * g i x := by
    intro x
    have hx := congrArg (fderiv ℝ U x) (b.sum_repr' x)
    rw [← hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_comm, Complex.real_smul]
  have hterm : ∀ i, 𝓕 (fun x => (⟪x, b i⟫ : ℂ) * g i x) ξ =
      -(𝓕 U ξ + ⟪ξ, b i⟫ * fderiv ℝ (𝓕 U) ξ (b i)) := by
    intro i
    have h1 := fderiv_fourier_apply (hgint i) (hgint1 i) (b i) ξ
    have h2 : 𝓕 (g i) = fun η => (2 * π * I * ⟪η, b i⟫) * 𝓕 U η := by
      ext η; exact fourier_fderiv_apply hU hd hD (b i) η
    have hdiffF : DifferentiableAt ℝ (𝓕 U) ξ :=
      (Real.differentiable_fourier hU hU1) ξ
    have h3 : fderiv ℝ (𝓕 (g i)) ξ (b i) =
        2 * π * I * (𝓕 U ξ + ⟪ξ, b i⟫ * fderiv ℝ (𝓕 U) ξ (b i)) := by
      rw [h2]
      have hlin : HasFDerivAt (fun η : V => (2 * π * I * ⟪η, b i⟫ : ℂ))
          ((2 * π * I : ℂ) • ((Complex.ofRealCLM).comp (innerSL ℝ (b i)))) ξ := by
        have := ((Complex.ofRealCLM).comp (innerSL ℝ (b i))).hasFDerivAt (x := ξ)
        convert this.const_smul (2 * π * I : ℂ) using 1
        ext η
        simp [real_inner_comm, smul_eq_mul]
      have hprod : HasFDerivAt (fun η => (2 * π * I * ⟪η, b i⟫ : ℂ) * 𝓕 U η) _ ξ :=
        hlin.mul hdiffF.hasFDerivAt
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      push_cast
      ring
    rw [h3] at h1
    have hpi : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : 𝓕 (fun x => (⟪x, b i⟫ : ℂ) * g i x) ξ * (-(2 * π * I)) =
        (2 * π * I) * (𝓕 U ξ + ⟪ξ, b i⟫ * fderiv ℝ (𝓕 U) ξ (b i)) := by
      rw [h1]; ring
    apply mul_left_cancel₀ hpi
    linear_combination (-1 : ℂ) * this
  -- linearity of the Fourier transform over the finite sum
  have hsum : 𝓕 (fun x => fderiv ℝ U x x) ξ =
      ∑ i, 𝓕 (fun x => (⟪x, b i⟫ : ℂ) * g i x) ξ := by
    simp only [Real.fourier_eq, hdec, Finset.smul_sum]
    rw [integral_finsetSum]
    intro i _
    rw [Real.fourierIntegral_convergent_iff]
    refine Integrable.mono' (hgint1 i) ?_ ?_
    · exact (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable.mul (hgint i).1
    · filter_upwards with x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      calc |⟪x, b i⟫| ≤ ‖x‖ * ‖b i‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ := by rw [b.orthonormal.1 i, mul_one]
  rw [hsum]
  simp only [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hξ : ∑ i, (⟪ξ, b i⟫ : ℂ) * fderiv ℝ (𝓕 U) ξ (b i) = fderiv ℝ (𝓕 U) ξ ξ := by
    have hx := congrArg (fderiv ℝ (𝓕 U) ξ) (b.sum_repr' ξ)
    rw [← hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_comm, Complex.real_smul]
  rw [hξ]
  ring

private lemma fourier_add' {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    𝓕 (fun x => f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private lemma fourier_const_mul' (c : ℂ) (f : V → ℂ) (ξ : V) :
    𝓕 (fun x => c * f x) ξ = c * 𝓕 f ξ := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  congr 1; ext x; ring

/-- Fourier transform of the Laplacian, written in an orthonormal basis. -/
private lemma fourier_laplacian_sum {U : V → ℂ} (hU : Integrable U) (hd : Differentiable ℝ U)
    (hD : Integrable (fderiv ℝ U))
    (hgd : ∀ i, Differentiable ℝ (fun x => fderiv ℝ U x (b i)))
    (hgD : ∀ i, Integrable (fderiv ℝ (fun x => fderiv ℝ U x (b i))))
    (ξ : V) :
    𝓕 (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ U y (b i)) x (b i)) ξ =
      -(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) * 𝓕 U ξ := by
  set g : ι → V → ℂ := fun i x => fderiv ℝ U x (b i) with hg
  have hgint : ∀ i, Integrable (g i) := fun i =>
    (ContinuousLinearMap.apply ℝ ℂ (b i)).integrable_comp hD
  have hterm : ∀ i, 𝓕 (fun x => fderiv ℝ (g i) x (b i)) ξ =
      (2 * π * I * ⟪ξ, b i⟫) ^ 2 * 𝓕 U ξ := by
    intro i
    rw [fourier_fderiv_apply (hgint i) (hgd i) (hgD i), fourier_fderiv_apply hU hd hD]
    ring
  have hint : ∀ i, Integrable (fun x => fderiv ℝ (g i) x (b i)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℂ (b i)).integrable_comp (hgD i)
  have hsum : 𝓕 (fun x => ∑ i, fderiv ℝ (g i) x (b i)) ξ =
      ∑ i, 𝓕 (fun x => fderiv ℝ (g i) x (b i)) ξ := by
    simp only [Real.fourier_eq, Finset.smul_sum]
    rw [integral_finsetSum]
    intro i _
    exact (Real.fourierIntegral_convergent_iff ξ).2 (hint i)
  rw [hsum]
  simp only [hterm]
  rw [← Finset.sum_mul]
  have hnorm : ∑ i, (2 * π * I * ⟪ξ, b i⟫) ^ 2 = (-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    have h := b.sum_inner_mul_inner ξ ξ
    have h' : ∑ i, (⟪ξ, b i⟫ : ℂ) ^ 2 = (‖ξ‖ ^ 2 : ℝ) := by
      rw [real_inner_self_eq_norm_sq] at h
      rw [← h]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (b i) ξ]; ring
    have : ∑ i, (2 * π * I * ⟪ξ, b i⟫) ^ 2 = (2 * π * I) ^ 2 * ∑ i, (⟪ξ, b i⟫ : ℂ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, h']
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hnorm]

/-- **Fourier transform of a decaying solution of the stationary Ornstein–Uhlenbeck equation.**
If `n U + DU(x)(x - y) + δ ΔU = 0`, then `𝓕 U ξ = 𝓕 U 0 · exp(-2π²δ‖ξ‖² - 2πi⟪ξ, y⟫)`. -/
private theorem fourier_eq_of_ou {U : V → ℂ} {δ : ℝ} (y : V) (hU : Integrable U)
    (hU1 : Integrable fun x => ‖x‖ * ‖U x‖) (hd : Differentiable ℝ U)
    (hD : Integrable (fderiv ℝ U)) (hD1 : Integrable fun x => ‖x‖ * ‖fderiv ℝ U x‖)
    (hgd : ∀ i, Differentiable ℝ (fun x => fderiv ℝ U x (b i)))
    (hgD : ∀ i, Integrable (fderiv ℝ (fun x => fderiv ℝ U x (b i))))
    (heq : ∀ x, (Fintype.card ι : ℂ) * U x + fderiv ℝ U x (x - y) +
      (δ : ℂ) * ∑ i, fderiv ℝ (fun y => fderiv ℝ U y (b i)) x (b i) = 0) (ξ : V) :
    𝓕 U ξ = 𝓕 U 0 *
      Complex.exp (-(2 * π ^ 2 * δ * ‖ξ‖ ^ 2 : ℝ) - 2 * π * I * ⟪ξ, y⟫) := by
  set Δs : V → ℂ := fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ U y (b i)) x (b i) with hΔs
  -- integrability of the pieces
  have hint1 : Integrable fun x => fderiv ℝ U x x := by
    refine Integrable.mono' hD1 ?_ ?_
    · exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := ℂ)).continuous
        |>.comp_aestronglyMeasurable
        (hD.aestronglyMeasurable.prodMk aestronglyMeasurable_id)
    · filter_upwards with x
      rw [mul_comm]; exact (fderiv ℝ U x).le_opNorm x
  have hinty : Integrable fun x => fderiv ℝ U x y :=
    (ContinuousLinearMap.apply ℝ ℂ y).integrable_comp hD
  have hint2 : Integrable Δs := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact (ContinuousLinearMap.apply ℝ ℂ (b i)).integrable_comp (hgD i)
  -- the Fourier-side identity
  have hid : ∀ η : V, fderiv ℝ (𝓕 U) η η =
      -((4 * π ^ 2 * δ * ‖η‖ ^ 2 : ℝ) + 2 * π * I * ⟪η, y⟫) * 𝓕 U η := by
    intro η
    have hz : (fun x => (Fintype.card ι : ℂ) * U x + (fderiv ℝ U x x + -fderiv ℝ U x y) +
        (δ : ℂ) * Δs x) = fun _ => 0 := by
      funext x; rw [← heq x, map_sub]; ring
    have h0 : 𝓕 (fun x => (Fintype.card ι : ℂ) * U x + (fderiv ℝ U x x + -fderiv ℝ U x y) +
        (δ : ℂ) * Δs x) η = 0 := by
      rw [hz]; simp [Real.fourier_eq]
    have hneg : 𝓕 (fun x => -fderiv ℝ U x y) η = -𝓕 (fun x => fderiv ℝ U x y) η := by
      have := fourier_const_mul' (-1 : ℂ) (fun x => fderiv ℝ U x y) η
      simpa using this
    rw [fourier_add' (f := fun x => (Fintype.card ι : ℂ) * U x +
          (fderiv ℝ U x x + -fderiv ℝ U x y))
        (g := fun x => (δ : ℂ) * Δs x) ((hU.const_mul _).add (hint1.add hinty.neg))
        (hint2.const_mul _),
      fourier_add' (f := fun x => (Fintype.card ι : ℂ) * U x)
        (g := fun x => fderiv ℝ U x x + -fderiv ℝ U x y) (hU.const_mul _) (hint1.add hinty.neg),
      fourier_add' (f := fun x => fderiv ℝ U x x) (g := fun x => -fderiv ℝ U x y) hint1
        hinty.neg, hneg, fourier_const_mul', fourier_const_mul',
      fourier_fderiv_self b hU hU1 hd hD hD1, fourier_fderiv_apply hU hd hD,
      fourier_laplacian_sum b hU hd hD hgd hgD] at h0
    push_cast at h0 ⊢
    linear_combination (-1 : ℂ) * h0
  -- the ray ODE
  have hdiff : Differentiable ℝ (𝓕 U) := Real.differentiable_fourier hU hU1
  set a : ℝ := 2 * π ^ 2 * δ * ‖ξ‖ ^ 2 with ha
  set c : ℂ := 2 * π * I * ⟪ξ, y⟫ with hc
  set φ : ℝ → ℂ := fun s => 𝓕 U (s • ξ) * Complex.exp ((a * s ^ 2 : ℝ) + s * c) with hφ
  have hray : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 𝓕 U (s • ξ)) (fderiv ℝ (𝓕 U) (s • ξ) ξ) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s • ξ) ξ s := by
      simpa using (hasDerivAt_id s).smul_const ξ
    exact (hdiff (s • ξ)).hasFDerivAt.comp_hasDerivAt s h1
  have hexp : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((a * s ^ 2 : ℝ) + s * c))
      (Complex.exp ((a * s ^ 2 : ℝ) + s * c) * ((2 * a * s : ℝ) + c)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => ((a * s ^ 2 : ℝ) : ℂ) + s * c) ((2 * a * s : ℝ) + c) s := by
      have h2 := ((hasDerivAt_pow 2 s).const_mul a).ofReal_comp
      have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c
      convert h2.add h3 using 1
      push_cast; ring
    exact h1.cexp
  have hφd : ∀ s : ℝ, s ≠ 0 → HasDerivAt φ 0 s := by
    intro s hs
    have h := (hray s).mul (hexp s)
    convert h using 1
    have hlin : fderiv ℝ (𝓕 U) (s • ξ) ξ =
        -((4 * π ^ 2 * δ * s * ‖ξ‖ ^ 2 : ℝ) + c) * 𝓕 U (s • ξ) := by
      have h2 := hid (s • ξ)
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left] at h2
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
      apply mul_left_cancel₀ hs'
      rw [← Complex.real_smul, h2, hc]
      simp only [conj_trivial]
      push_cast; ring
    rw [hlin, ha]
    push_cast; ring
  have hcont : Continuous φ := by
    refine (hdiff.continuous.comp (continuous_id.smul continuous_const)).mul ?_
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.pow 2))).add
      (Complex.continuous_ofReal.mul continuous_const))
  have hconst : ∀ t : ℝ, 0 < t → φ t = φ 1 := by
    intro t ht
    refine isOpen_Ioi.is_const_of_deriv_eq_zero (s := Set.Ioi (0 : ℝ)) isPreconnected_Ioi ?_ ?_
      (Set.mem_Ioi.2 ht) (Set.mem_Ioi.2 one_pos)
    · intro s hs; exact (hφd s (ne_of_gt hs)).differentiableAt.differentiableWithinAt
    · intro s hs; exact (hφd s (ne_of_gt hs)).deriv
  have h01 : φ 0 = φ 1 := by
    have hlim : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim' : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 1)) := by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using hconst t ht
    exact tendsto_nhds_unique hlim hlim'
  have e0 : φ 0 = 𝓕 U 0 := by simp [hφ]
  have e1 : φ 1 = 𝓕 U ξ * Complex.exp ((a : ℂ) + c) := by simp [hφ]
  rw [e0, e1] at h01
  rw [h01, mul_assoc, ← Complex.exp_add, ha, hc]
  push_cast
  ring_nf
  simp

/-- **Uniqueness for the stationary Ornstein–Uhlenbeck equation** (complex form). -/
private theorem eq_zero_of_ou {U : V → ℂ} {δ : ℝ} (y : V) (hU : Integrable U)
    (hU1 : Integrable fun x => ‖x‖ * ‖U x‖) (hd : Differentiable ℝ U)
    (hD : Integrable (fderiv ℝ U)) (hD1 : Integrable fun x => ‖x‖ * ‖fderiv ℝ U x‖)
    (hgd : ∀ i, Differentiable ℝ (fun x => fderiv ℝ U x (b i)))
    (hgD : ∀ i, Integrable (fderiv ℝ (fun x => fderiv ℝ U x (b i))))
    (heq : ∀ x, (Fintype.card ι : ℂ) * U x + fderiv ℝ U x (x - y) +
      (δ : ℂ) * ∑ i, fderiv ℝ (fun y => fderiv ℝ U y (b i)) x (b i) = 0) (hint : ∫ x, U x = 0) :
    U = 0 := by
  have h0 : 𝓕 U 0 = 0 := by simpa [Real.fourier_eq] using hint
  have hF : 𝓕 U = 0 := by
    ext ξ
    rw [fourier_eq_of_ou b y hU hU1 hd hD hD1 hgd hgD heq ξ, h0, zero_mul]
    rfl
  have hinv := hd.continuous.fourierInv_fourier_eq hU (by rw [hF]; exact integrable_zero _ _ _)
  rw [← hinv, hF]
  ext x
  simp [Real.fourierInv_eq]

/-- **Integrability from polynomial decay.** If `g : V → F` is almost everywhere strongly
measurable and `(1 + ‖x‖)^(dim V + 2) ‖g x‖ ≤ C` for every `x`, then `g` and `x ↦ ‖x‖ ‖g x‖` are
integrable.
Source: derived here. -/
lemma integrable_of_poly_decay {F : Type*} [NormedAddCommGroup F] {g : V → F}
    (hg : AEStronglyMeasurable g) {C : ℝ}
    (h : ∀ x, (1 + ‖x‖) ^ (Module.finrank ℝ V + 2) * ‖g x‖ ≤ C) :
    Integrable g ∧ Integrable fun x => ‖x‖ * ‖g x‖ := by
  have h1 : Integrable fun x : V => (1 + ‖x‖) ^ (-(Module.finrank ℝ V + 2 : ℝ)) :=
    integrable_one_add_norm (by linarith)
  have h2 : Integrable fun x : V => (1 + ‖x‖) ^ (-(Module.finrank ℝ V + 1 : ℝ)) :=
    integrable_one_add_norm (by linarith)
  have hpos : ∀ x : V, 0 < 1 + ‖x‖ := fun x => by positivity
  have hbound : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-(Module.finrank ℝ V + 2 : ℝ)) := by
    intro x
    rw [Real.rpow_neg (hpos x).le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    have := h x
    exact_mod_cast this
  constructor
  · exact (h1.const_mul C).mono' hg (ae_of_all _ hbound)
  · refine (h2.const_mul C).mono' (continuous_norm.aestronglyMeasurable.mul hg.norm)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_norm, norm_norm]
    have hx := hbound x
    calc ‖x‖ * ‖g x‖ ≤ (1 + ‖x‖) * (C * (1 + ‖x‖) ^ (-(Module.finrank ℝ V + 2 : ℝ))) := by
          gcongr; linarith
      _ = C * (1 + ‖x‖) ^ (-(Module.finrank ℝ V + 1 : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_one_add' (hpos x).le (by
            have : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
            linarith)]
          congr 2; ring

-- The uniqueness theorem with the Laplacian written in the orthonormal basis `b`.
private theorem eq_zero_of_ou_real_basis {u : V → ℝ} {δ : ℝ} (y : V) (hu : ContDiff ℝ 2 u) {C : ℝ}
    (hdec : ∀ x, (1 + ‖x‖) ^ (Module.finrank ℝ V + 2) *
      (‖u x‖ + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖) ≤ C)
    (heq : ∀ x, (Fintype.card ι : ℝ) * u x + fderiv ℝ u x (x - y) +
      δ * ∑ i, fderiv ℝ (fun z => fderiv ℝ u z (b i)) x (b i) = 0)
    (hint : ∫ x, u x = 0) : u = 0 := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hfdd : Differentiable ℝ (fderiv ℝ u) := hfd.differentiable (by norm_num)
  have hfdc : Continuous (fderiv ℝ (fderiv ℝ u)) := hfd.continuous_fderiv (by norm_num)
  set U : V → ℂ := fun x => (u x : ℂ) with hU
  have hUd : ∀ x, HasFDerivAt U (Complex.ofRealCLM.comp (fderiv ℝ u x)) x := fun x =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hd x).hasFDerivAt
  have hUfd : fderiv ℝ U = fun x => Complex.ofRealCLM.comp (fderiv ℝ u x) := by
    ext x : 1; exact (hUd x).fderiv
  -- directional derivatives
  have hgfun : ∀ i, (fun x => fderiv ℝ U x (b i)) = fun x => ((fderiv ℝ u x (b i) : ℝ) : ℂ) := by
    intro i; ext x; rw [hUfd]; rfl
  have hgd' : ∀ i x, HasFDerivAt (fun z => fderiv ℝ u z (b i))
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ u) x)) x := fun i x =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x (hfdd x).hasFDerivAt
  have hgU : ∀ i x, HasFDerivAt (fun x => fderiv ℝ U x (b i))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp
        (fderiv ℝ (fderiv ℝ u) x))) x := by
    intro i x; rw [hgfun i]; exact Complex.ofRealCLM.hasFDerivAt.comp x (hgd' i x)
  -- bounds
  have hb1 : ∀ x, (1 + ‖x‖) ^ (Module.finrank ℝ V + 2) * ‖U x‖ ≤ C := fun x => by
    refine le_trans ?_ (hdec x)
    gcongr
    rw [Complex.norm_real]; linarith [norm_nonneg (fderiv ℝ u x),
      norm_nonneg (fderiv ℝ (fderiv ℝ u) x)]
  have hb2 : ∀ x, (1 + ‖x‖) ^ (Module.finrank ℝ V + 2) * ‖fderiv ℝ U x‖ ≤ C := fun x => by
    refine le_trans ?_ (hdec x)
    gcongr
    rw [hUfd]
    calc ‖Complex.ofRealCLM.comp (fderiv ℝ u x)‖ ≤ ‖Complex.ofRealCLM‖ * ‖fderiv ℝ u x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ u x‖ := by gcongr; exact Complex.ofRealCLM_norm.le
      _ ≤ _ := by linarith [norm_nonneg (u x), norm_nonneg (fderiv ℝ (fderiv ℝ u) x)]
  have hb3 : ∀ i x, (1 + ‖x‖) ^ (Module.finrank ℝ V + 2) *
      ‖fderiv ℝ (fun x => fderiv ℝ U x (b i)) x‖ ≤ C := fun i x => by
    refine le_trans ?_ (hdec x)
    gcongr
    rw [(hgU i x).fderiv]
    calc ‖Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp
          (fderiv ℝ (fderiv ℝ u) x))‖
        ≤ ‖Complex.ofRealCLM‖ * (‖ContinuousLinearMap.apply ℝ ℝ (b i)‖ *
            ‖fderiv ℝ (fderiv ℝ u) x‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 * (1 * ‖fderiv ℝ (fderiv ℝ u) x‖) := by
          gcongr
          · exact Complex.ofRealCLM_norm.le
          · exact (ContinuousLinearMap.apply ℝ ℝ (b i)).opNorm_le_bound zero_le_one
              (fun L => by rw [one_mul]; simpa [b.orthonormal.1 i] using L.le_opNorm (b i))
      _ ≤ _ := by linarith [norm_nonneg (u x), norm_nonneg (fderiv ℝ u x)]
  -- continuity for measurability
  have hUc : Continuous U := Complex.continuous_ofReal.comp hu.continuous
  have hUfdc : Continuous (fderiv ℝ U) := by
    rw [hUfd]; exact continuous_const.clm_comp (hu.continuous_fderiv (by norm_num))
  have hgUc : ∀ i, Continuous (fderiv ℝ (fun x => fderiv ℝ U x (b i))) := by
    intro i
    have : fderiv ℝ (fun x => fderiv ℝ U x (b i)) = fun x => Complex.ofRealCLM.comp
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ u) x)) := by
      ext x : 1; exact (hgU i x).fderiv
    rw [this]; fun_prop
  obtain ⟨hI1, hI1'⟩ := integrable_of_poly_decay hUc.aestronglyMeasurable hb1
  obtain ⟨hI2, hI2'⟩ := integrable_of_poly_decay hUfdc.aestronglyMeasurable hb2
  have hI3 : ∀ i, Integrable (fderiv ℝ (fun x => fderiv ℝ U x (b i))) := fun i =>
    (integrable_of_poly_decay (hgUc i).aestronglyMeasurable (hb3 i)).1
  have hUeq : ∀ x, (Fintype.card ι : ℂ) * U x + fderiv ℝ U x (x - y) +
      (δ : ℂ) * ∑ i, fderiv ℝ (fun y => fderiv ℝ U y (b i)) x (b i) = 0 := by
    intro x
    have h := congrArg (fun r : ℝ => (r : ℂ)) (heq x)
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_zero] at h
    have hs : ∑ i, fderiv ℝ (fun y => fderiv ℝ U y (b i)) x (b i) =
        ∑ i, ((fderiv ℝ (fun z => fderiv ℝ u z (b i)) x (b i) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hgU i x).fderiv, (hgd' i x).fderiv]
      rfl
    rw [hs, ← h, hUfd]
    rfl
  have hUint : ∫ x, U x = 0 := by
    change ∫ x, ((u x : ℝ) : ℂ) = 0
    rw [integral_complex_ofReal, hint]; simp
  have hzero := eq_zero_of_ou b y hI1 hI1' (fun x => (hUd x).differentiableAt) hI2 hI2'
    (fun i x => (hgU i x).differentiableAt) hI3 hUeq hUint
  ext x
  have := congrFun hzero x
  simpa [hU] using this

omit [MeasurableSpace V] [BorelSpace V] in
private lemma laplacian_eq_sum_fderiv_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {u : V → ℝ} (hu : ContDiff ℝ 2 u) (x : V) :
    Δ u x = ∑ i, fderiv ℝ (fun z => fderiv ℝ u z (b i)) x (b i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x (hfd x).hasFDerivAt
  rw [show (fun z => fderiv ℝ u z (b i)) =
    (ContinuousLinearMap.apply ℝ ℝ (b i)) ∘ fderiv ℝ u from rfl, h.fderiv, iteratedFDeriv_two_apply]
  rfl

/-- **Uniqueness for the stationary Ornstein–Uhlenbeck equation.** Let `y : V` and `δ : ℝ`. If
`u : V → ℝ` is `C²`, if `u`, `Du` and `D²u` decay like `(1 + ‖x‖)^(-(dim V + 2))`, if `u` solves
`dim V · u + Du(x)(x - y) + δ Δu = 0` (the divergence form `∇ · ((x - y) u + δ ∇u) = 0`)
everywhere, where `Δ` is Mathlib's Laplacian, and if `∫ u = 0`, then `u = 0`.
Source: derived here. -/
theorem eq_zero_of_ou_real {u : V → ℝ} {δ : ℝ} (y : V) (hu : ContDiff ℝ 2 u) {C : ℝ}
    (hdec : ∀ x, (1 + ‖x‖) ^ (Module.finrank ℝ V + 2) *
      (‖u x‖ + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖) ≤ C)
    (heq : ∀ x, (Module.finrank ℝ V : ℝ) * u x + fderiv ℝ u x (x - y) + δ * Δ u x = 0)
    (hint : ∫ x, u x = 0) : u = 0 := by
  refine eq_zero_of_ou_real_basis (stdOrthonormalBasis ℝ V) (δ := δ) y hu hdec (fun x => ?_) hint
  rw [Fintype.card_fin, ← laplacian_eq_sum_fderiv_fderiv _ hu x]
  exact heq x

end MathlibExt.Analysis.Fourier.OrnsteinUhlenbeck
