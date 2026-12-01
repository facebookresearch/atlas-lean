/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MellinTransform
public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity
import MathlibExt.Analysis.MellinInverseProductOfTransforms
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Bounding Oesterlé's `J(U*)` by a dominating Dirichlet series

In Oesterlé's §3.4 the integral `J(U*)` of his fundamental identity is rewritten, by the change of
variables `s ↦ s + 1/2`, as an integral over a line `Re s = σ` (3.4.1). The kernel
`K(x) = ∫ d^{s-1/2} γ(s + 1/2) x^{-s} (s - 1/2)^{-3} ds/(2πi)` is nonnegative for `x > 0`, by
Lemme 2 of §3.3, since `Γ(s + 1/2)` is the transform `∫ t^{-s} dμ(t)` of the image `μ` of
`e^{-u} u^{-1/2} du` under `u ↦ u⁻¹`. Expanding the Dirichlet series `Ψ(s + 1/2) H(s + 1/2)`
termwise then bounds `|J(U*)|` by the same integral with any dominating series with nonnegative
coefficients (3.4.2).

## Proof

`μ = e^{-1/t} t^{-3/2} dt` on `(0, ∞)`, whose transform comes from `mellin_comp_inv`,
`mellin_cpow_smul` and `Complex.GammaIntegral_eq_mellin`. The kernel is a positive multiple of the
integral of Lemme 2 (`mellinInv_prod_transform_inv_sub_pow`) for `μ_1 = μ_2 = μ`, `a = 1/2`, `m = 3`
at `x/(dM)`, which also gives its integrability; then `integral_tsum_of_summable_integral_norm`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleFundamentalIdentity

namespace OesterleDominatingSeriesBound

-- The kernel `K(x) = ∫ d^{s-1/2} γ(s + 1/2) x^{-s} (s - 1/2)^{-3} ds/(2πi)` of Oesterlé's
-- (3.4.2) on the line `s = σ + it`, with `γ(s) = M^s Γ(s)²` and the normalisation of `mellinInv`.
private noncomputable def kernel (d M σ x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ t : ℝ,
    (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
        (x : ℂ) ^ (-((σ : ℂ) + t * I)) * (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹

-- The density `e^{-1/t} t^{-3/2}` of the image of `e^{-u} u^{-1/2} du` under `u ↦ u⁻¹`.
private noncomputable def rho (t : ℝ) : ℝ := Real.exp (-t⁻¹) * t⁻¹ ^ (3 / 2 : ℝ)

-- The image of `e^{-u} u^{-1/2} du` under `u ↦ u⁻¹`, as a measure on `ℝ`: the measure of
-- density `e^{-1/t} t^{-3/2}`, whose transform `∫ t^{-s} dμ` is `Γ(s + 1/2)`
-- (`transform_gammaMeasure`); public for the comparisons of (3.4.3).
noncomputable def gammaMeasure : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (Real.exp (-t⁻¹) * t⁻¹ ^ (3 / 2 : ℝ))

private theorem gammaMeasure_eq :
    gammaMeasure = volume.withDensity fun t => ENNReal.ofReal (rho t) := rfl

private theorem measurable_rho : Measurable rho := by
  unfold rho; fun_prop

private theorem rho_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ rho t :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (inv_nonneg.2 ht.le) _)

-- `u ↦ e^{-u} u^{3/2}`, so that `rho t = h (t⁻¹)`.
private noncomputable def hC (u : ℝ) : ℂ := ((Real.exp (-u) * u ^ (3 / 2 : ℝ) : ℝ) : ℂ)

private theorem hC_eq {u : ℝ} (hu : u ∈ Ioi 0) :
    hC u = (u : ℂ) ^ ((3 / 2 : ℝ) : ℂ) • ((Real.exp (-u) : ℝ) : ℂ) := by
  rw [hC, smul_eq_mul, ofReal_mul, ofReal_cpow (le_of_lt hu), mul_comm]

private theorem mellinConvergent_hC {s : ℂ} (hs : -1 / 2 < s.re) :
    MellinConvergent hC (s - 1) := by
  have h : MellinConvergent (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ)) (s - 1 + (3 / 2 : ℝ)) := by
    have hre : 0 < (s - 1 + ((3 / 2 : ℝ) : ℂ)).re := by
      simp only [sub_re, add_re, one_re, ofReal_re]; linarith
    refine (Complex.GammaIntegral_convergent hre).congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, mul_comm]
  rw [← MellinConvergent.cpow_smul] at h
  exact h.congr_fun (fun u hu => by simp only [hC_eq hu]) measurableSet_Ioi

private theorem mellin_hC {s : ℂ} (hs : -1 / 2 < s.re) :
    mellin hC (s - 1) = Gamma (s + 1 / 2) := by
  have hre : 0 < (s + 1 / 2).re := by
    simp only [add_re, div_ofNat_re, one_re]; linarith
  rw [Complex.Gamma_eq_integral hre, Complex.GammaIntegral_eq_mellin]
  have h : mellin hC (s - 1) =
      mellin (fun u : ℝ => (u : ℂ) ^ ((3 / 2 : ℝ) : ℂ) • ((Real.exp (-u) : ℝ) : ℂ)) (s - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hC_eq hu]
  rw [h, mellin_cpow_smul]
  congr 1
  push_cast
  ring

private theorem rho_eq (t : ℝ) : ((rho t : ℝ) : ℂ) = hC t⁻¹ := rfl

private theorem mellinConvergent_rho {s : ℂ} (hs : -1 / 2 < s.re) :
    MellinConvergent (fun t : ℝ => ((rho t : ℝ) : ℂ)) (1 - s) := by
  have h := (MellinConvergent.comp_rpow (f := hC) (s := 1 - s) (a := -1) (by norm_num)).2 (by
    have : (1 - s) / ((-1 : ℝ) : ℂ) = s - 1 := by push_cast; ring
    rw [this]; exact mellinConvergent_hC hs)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [rho_eq, Real.rpow_neg_one]

-- `∫_{(0, ∞)} t^{-s} dμ_Γ(t) = Γ(s + 1/2)` for `Re s > -1/2`.
theorem transform_gammaMeasure {s : ℂ} (hs : -1 / 2 < s.re) :
    ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂gammaMeasure = Gamma (s + 1 / 2) := by
  rw [gammaMeasure_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_rho.ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    measurableSet_Ioi]
  have h : ∫ t in Ioi 0, (ENNReal.ofReal (rho t)).toReal • (t : ℂ) ^ (-s) =
      mellin (fun t : ℝ => ((rho t : ℝ) : ℂ)) (1 - s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [ENNReal.toReal_ofReal (rho_nonneg ht), smul_eq_mul, Complex.real_smul,
      show (1 - s) - 1 = -s by ring, mul_comm]
  rw [h]
  simp only [rho_eq]
  rw [mellin_comp_inv, show -(1 - s) = s - 1 by ring, mellin_hC hs]

-- `t^{-σ}` is integrable on `(0, ∞)` for `μ_Γ` when `σ > -1/2`.
theorem integrableOn_gammaMeasure {σ : ℝ} (hσ : -1 / 2 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) gammaMeasure := by
  rw [IntegrableOn, gammaMeasure_eq, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff measurable_rho.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (1 - (σ : ℂ) - 1) • ((rho t : ℝ) : ℂ)‖) (Ioi 0) :=
    (mellinConvergent_rho (s := σ) (by simpa using hσ)).norm
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
  have ht' : (0 : ℝ) < t := ht
  rw [ENNReal.toReal_ofReal (rho_nonneg ht'), norm_smul, norm_real, Real.norm_of_nonneg
    (rho_nonneg ht'), Complex.norm_cpow_eq_rpow_re_of_pos ht']
  simp

open scoped ComplexOrder

-- The integrand of `kernel d M σ x` at `t`.
private noncomputable def kernelIntegrand (d M σ x t : ℝ) : ℂ :=
  (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
    ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      (x : ℂ) ^ (-((σ : ℂ) + t * I)) * (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹

private theorem kernel_eq_integral (d M σ x : ℝ) :
    kernel d M σ x = (1 / (2 * Real.pi)) • ∫ t : ℝ, kernelIntegrand d M σ x t := rfl

-- The kernel is Mathlib's inverse Mellin transform of `d^{s-1/2} γ(s + 1/2) (s - 1/2)^{-3}`.
private theorem kernel_eq_mellinInv (d M σ x : ℝ) :
    kernel d M σ x = mellinInv σ (fun s => (d : ℂ) ^ (s - 1 / 2) *
      ((M : ℂ) ^ (s + 1 / 2) * Gamma (s + 1 / 2) ^ 2) * ((s - 1 / 2) ^ 3)⁻¹) x := by
  rw [kernel, mellinInv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  ring

-- `d^{s-1/2} M^{s+1/2} x^{-s} = d^{-1/2} M^{1/2} (x/(dM))^{-s}` for positive reals; public for
-- the comparisons of (3.4.3).
theorem cpow_split {d M x : ℝ} (hd : 0 < d) (hM : 0 < M) (hx : 0 ≤ x) (s : ℂ) :
    (d : ℂ) ^ (s - 1 / 2) * (M : ℂ) ^ (s + 1 / 2) * (x : ℂ) ^ (-s) =
      ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((x * (d * M)⁻¹ : ℝ) : ℂ) ^ (-s) := by
  have hd0 : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have harg : ((d * M : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg (mul_pos hd hM).le]; exact Real.pi_pos.ne
  have hinv : (((d * M)⁻¹ : ℝ) : ℂ) ^ (-s) = (d : ℂ) ^ s * (M : ℂ) ^ s := by
    rw [ofReal_inv, inv_cpow _ _ harg, cpow_neg ((d * M : ℝ) : ℂ) s, inv_inv, ofReal_mul,
      mul_cpow_ofReal_nonneg hd.le hM.le]
  have hC : ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((d : ℂ) ^ ((1 / 2 : ℝ) : ℂ))⁻¹ * (M : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow hd.le, ofReal_cpow hM.le, ofReal_neg, cpow_neg]
  rw [ofReal_mul x, mul_cpow_ofReal_nonneg hx (inv_nonneg.2 (mul_pos hd hM).le), hinv, hC,
    cpow_sub _ _ hd0, cpow_add _ _ hM0]
  push_cast
  field_simp

-- The kernel's integrand is a positive multiple of the integrand of Lemme 2 at `x/(dM)`.
private theorem kernelIntegrand_eq {d M σ x : ℝ} (hd : 0 < d) (hM : 0 < M) (hx : 0 ≤ x)
    (hσ : 0 < σ) (t : ℝ) :
    kernelIntegrand d M σ x t =
      ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (((x * (d * M)⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) •
          ((∏ _j : Fin 2, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂gammaMeasure) *
            (((σ : ℂ) + t * I - ((1 / 2 : ℝ) : ℂ)) ^ 3)⁻¹)) := by
  have hre : -1 / 2 < ((σ : ℂ) + t * I).re := by simp; linarith
  have h := cpow_split hd hM hx ((σ : ℂ) + t * I)
  rw [Fin.prod_univ_two, transform_gammaMeasure hre, kernelIntegrand, smul_eq_mul]
  push_cast at h ⊢
  linear_combination
    (Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2 * (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) * h

private theorem integrable_kernelIntegrand {d M σ x : ℝ} (hd : 0 < d) (hM : 0 < M) (hx : 0 < x)
    (hσ : 1 / 2 < σ) : Integrable (kernelIntegrand d M σ x) := by
  have hpos : 0 < x * (d * M)⁻¹ := mul_pos hx (inv_pos.2 (mul_pos hd hM))
  have h := mellinInv_prod_transform_inv_sub_pow (r := 2) (m := 3) (by norm_num) hσ
    (fun _ => gammaMeasure) (fun _ => integrableOn_gammaMeasure (by linarith))
  refine (h.1 _ hpos).const_mul
    ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) |>.congr ?_
  exact Filter.Eventually.of_forall fun t =>
    (kernelIntegrand_eq hd hM hx.le (by linarith) t).symm

private theorem kernel_nonneg' {d M σ x : ℝ} (hd : 0 < d) (hM : 0 < M) (hx : 0 < x)
    (hσ : 1 / 2 < σ) : 0 ≤ kernel d M σ x := by
  have hpos : 0 < x * (d * M)⁻¹ := mul_pos hx (inv_pos.2 (mul_pos hd hM))
  have hJ := (mellinInv_prod_transform_inv_sub_pow (r := 2) (m := 3) (by norm_num) hσ
    (fun _ => gammaMeasure) (fun _ => integrableOn_gammaMeasure (by linarith))).2.2.1 _ hpos
  have hK : kernel d M σ x = ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      mellinInv σ (fun s => (∏ _j : Fin 2, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂gammaMeasure) *
        ((s - ((1 / 2 : ℝ) : ℂ)) ^ 3)⁻¹) (x * (d * M)⁻¹) := by
    rw [kernel_eq_integral, mellinInv, mul_smul_comm, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      kernelIntegrand_eq hd hM hx.le (by linarith) t)
  rw [hK]
  refine mul_nonneg ?_ hJ
  exact_mod_cast (mul_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hM.le _))

private theorem kernel_zero (d M σ : ℝ) (hσ : 0 < σ) : kernel d M σ 0 = 0 := by
  rw [kernel_eq_integral]
  have : ∀ t : ℝ, kernelIntegrand d M σ 0 t = 0 := fun t => by
    have hs : -((σ : ℂ) + t * I) ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith
    simp only [kernelIntegrand, ofReal_zero, zero_cpow hs, mul_zero, zero_mul]
  simp [this]

private theorem norm_kernelIntegrand {d M σ x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖kernelIntegrand d M σ x t‖ = x ^ (-σ) * ‖kernelIntegrand d M σ 1 t‖ := by
  simp only [kernelIntegrand, norm_mul, ofReal_one, one_cpow, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, add_zero]
  ring

-- The kernel's size: `‖b n K(n)‖ ≤ C ‖b n n^{-σ}‖`.
private theorem norm_mul_kernel_le {d M σ : ℝ} (hσ : 1 / 2 < σ)
    (b : ℕ → ℂ) (n : ℕ) :
    ‖b n * kernel d M σ n‖ ≤
      ‖LSeries.term b σ n‖ * ((1 / (2 * Real.pi)) * ∫ t, ‖kernelIntegrand d M σ 1 t‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [kernel_zero d M σ (by linarith)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_mul, LSeries.norm_term_eq, ofReal_re, kernel_eq_integral, norm_smul]
  simp only [hn.ne', ↓reduceIte]
  have hI : ‖∫ t, kernelIntegrand d M σ n t‖ ≤
      (n : ℝ) ^ (-σ) * ∫ t, ‖kernelIntegrand d M σ 1 t‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => norm_kernelIntegrand hn' t)
  have h2pi : ‖(1 / (2 * Real.pi) : ℝ)‖ = 1 / (2 * Real.pi) := by
    rw [Real.norm_of_nonneg (by positivity)]
  rw [h2pi, Real.rpow_neg hn'.le] at *
  calc ‖b n‖ * (1 / (2 * Real.pi) * ‖∫ t, kernelIntegrand d M σ n t‖)
      ≤ ‖b n‖ * (1 / (2 * Real.pi) * ((n : ℝ) ^ σ)⁻¹ * ∫ t, ‖kernelIntegrand d M σ 1 t‖) := by
        rw [mul_assoc (1 / (2 * Real.pi))]
        gcongr
    _ = ‖b n‖ / (n : ℝ) ^ σ * (1 / (2 * Real.pi) * ∫ t, ‖kernelIntegrand d M σ 1 t‖) := by
        ring

-- Expanding a Dirichlet series under the line integral of the kernel.
private theorem lineIntegral_eq_tsum {d M σ : ℝ} (hd : 0 < d) (hM : 0 < M) (hσ : 1 / 2 < σ)
    (b : ℕ → ℂ) (hb : Summable fun n => ‖LSeries.term b σ n‖) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
            LSeries b ((σ : ℂ) + t * I) * (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ =
      ∑' n, b n * kernel d M σ n := by
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term b ((σ : ℂ) + t * I) n * kernelIntegrand d M σ 1 t
    with hF
  have hK1 := integrable_kernelIntegrand hd hM one_pos hσ
  have hterm : ∀ (n : ℕ) (t : ℝ), ‖LSeries.term b ((σ : ℂ) + t * I) n‖ = ‖LSeries.term b σ n‖ := by
    intro n t; simp [LSeries.norm_term_eq]
  have hFn : ∀ n, ∫ t, F n t = (2 * Real.pi : ℝ) • (b n * kernel d M σ n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, kernel_zero d M σ (by linarith)]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [kernel_eq_integral, mul_smul_comm, smul_smul, mul_one_div_cancel (by positivity), one_smul,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hF, kernelIntegrand, LSeries.term_of_ne_zero hn.ne', ofReal_one, one_cpow, mul_one,
      ofReal_natCast, div_eq_mul_inv, ← cpow_neg]
    ring
  have hint : ∀ n, Integrable (F n) := fun n => by
    have : F n = fun t : ℝ => LSeries.term b ((σ : ℂ) + t * I) n * kernelIntegrand d M σ 1 t :=
      rfl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF]
    refine (hK1.norm.const_mul ‖LSeries.term b σ n‖).mono' ?_ ?_
    · rw [this]
      refine Continuous.aestronglyMeasurable ?_ |>.mul hK1.aestronglyMeasurable
      simp only [LSeries.term_of_ne_zero hn.ne']
      refine continuous_const.div ?_ ?_
      · exact continuous_const.cpow (by fun_prop) fun _ => Or.inl (by exact_mod_cast hn)
      · intro t; exact cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast hn.ne'))
    · exact Filter.Eventually.of_forall fun t => le_of_eq (by rw [this, norm_mul, hterm])
  have hnorm : ∀ n, ∫ t, ‖F n t‖ = ‖LSeries.term b σ n‖ * ∫ t, ‖kernelIntegrand d M σ 1 t‖ := by
    intro n
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp [hF, hterm])
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simp only [hnorm]; exact hb.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hpt : ∀ t : ℝ, ∑' n, F n t =
      (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
            LSeries b ((σ : ℂ) + t * I) * (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ := by
    intro t
    rw [show (fun n => F n t) = fun n => LSeries.term b ((σ : ℂ) + t * I) n *
      kernelIntegrand d M σ 1 t from rfl, tsum_mul_right, LSeries]
    simp only [kernelIntegrand, ofReal_one, one_cpow, mul_one]
    ring
  simp_rw [← hpt, ← hswap, hFn]
  rw [tsum_const_smul'' (2 * Real.pi : ℝ), smul_smul, one_div_mul_cancel (by positivity), one_smul]

end OesterleDominatingSeriesBound

open OesterleDominatingSeriesBound
open scoped ComplexOrder

/-- **Bounding `J(U*)` by a dominating Dirichlet series.** Let `d, M > 0`, put
`γ(s) = M^s Γ(s)²`, and for `σ > 1/2` and `x > 0` let
$$K(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} d^{s-1/2}\gamma(s+\tfrac12)\,x^{-s}
  (s-\tfrac12)^{-3}\,\frac{ds}{2\pi i}.$$
Then:
1. (3.4.1) for every Dirichlet series `Ψ = L(ψ, ·)`, every function `H` and every `σ`, the integral
   `∫_{σ+1/2} d^{s-1} γ(s) Ψ(s) H(s) (s-1)^{-3} ds/(2πi)` of Oesterlé's fundamental identity equals
   `∫_σ d^{s-1/2} γ(s+1/2) Ψ(s+1/2) H(s+1/2) (s-1/2)^{-3} ds/(2πi)`;
2. `K(x)` is real and nonnegative for every `x > 0`;
3. (3.4.2) if `σ > 1/2`, `Ψ(s+1/2) H(s+1/2) = Σ c_n n^{-s}` on the line `Re s = σ`, and `φ_n` are
   real numbers with `|c_n| ≤ φ_n` and `Σ φ_n n^{-σ}` absolutely convergent, then
   `∫_σ d^{s-1/2} γ(s+1/2) φ(s) (s-1/2)^{-3} ds/(2πi)`, where `φ(s) = Σ φ_n n^{-s}`, is real and at
   least the absolute value of the integral in 1.

Here the integrals are `oesterleIntegral` and its normalisation `(2π)⁻¹ ∫_ℝ … dt` on
`s = σ + it`, `K(x)` is Mathlib's
`mellinInv σ (fun s => d^(s - 1/2) * (M^(s + 1/2) * Γ(s + 1/2)^2) * ((s - 1/2)^3)⁻¹) x`, and 2 and 3
are stated in `ComplexOrder`. For Oesterlé's `J(U*)`, `H` is `G(U*, ·)`. Oesterlé applies 3, under
his condition (C1), with `φ` the square of the reduced-forms series less the terms
`a(q)^{-s} a(q')^{-s} ζ(2s)²` with `a(q) a(q') < U` (§3.4, p. 316); this theorem does not prove that
domination.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.1)–(3.4.2) (p. 316). -/
theorem oesterleIntegral_shift_kernel_nonneg_norm_le {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    (∀ (ψ : ℕ → ℂ) (H : ℂ → ℂ) (σ : ℝ),
      oesterleIntegral d M ψ H (σ + 1 / 2) =
        (1 / (2 * Real.pi)) • ∫ t : ℝ,
          (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
            ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
              LSeries ψ ((σ : ℂ) + t * I + 1 / 2) * H ((σ : ℂ) + t * I + 1 / 2) *
                (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ∧
    (∀ σ x : ℝ, 1 / 2 < σ → 0 < x → 0 ≤ mellinInv σ (fun s => (d : ℂ) ^ (s - 1 / 2) *
      ((M : ℂ) ^ (s + 1 / 2) * Gamma (s + 1 / 2) ^ 2) * ((s - 1 / 2) ^ 3)⁻¹) x) ∧
    (∀ (ψ : ℕ → ℂ) (H : ℂ → ℂ) (c : ℕ → ℂ) (φ : ℕ → ℝ) (σ : ℝ), 1 / 2 < σ →
      (∀ t : ℝ, LSeries ψ ((σ : ℂ) + t * I + 1 / 2) * H ((σ : ℂ) + t * I + 1 / 2) =
        LSeries c ((σ : ℂ) + t * I)) →
      (∀ n, ‖c n‖ ≤ φ n) → LSeriesSummable (fun n => (φ n : ℂ)) σ →
      ((‖oesterleIntegral d M ψ H (σ + 1 / 2)‖ : ℝ) : ℂ) ≤
        (1 / (2 * Real.pi)) • ∫ t : ℝ,
          (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
            ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
              LSeries (fun n => (φ n : ℂ)) ((σ : ℂ) + t * I) *
                (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) := by
  have hshift : ∀ (ψ : ℕ → ℂ) (H : ℂ → ℂ) (σ : ℝ),
      oesterleIntegral d M ψ H (σ + 1 / 2) =
        (1 / (2 * Real.pi)) • ∫ t : ℝ,
          (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
            ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
              LSeries ψ ((σ : ℂ) + t * I + 1 / 2) * H ((σ : ℂ) + t * I + 1 / 2) *
                (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ := by
    intro ψ H σ
    rw [oesterleIntegral]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [oesterleIntegrand]
    have h1 : ((σ + 1 / 2 : ℝ) : ℂ) + t * I = (σ : ℂ) + t * I + 1 / 2 := by push_cast; ring
    rw [h1, show (σ : ℂ) + t * I + 1 / 2 - 1 = (σ : ℂ) + t * I - 1 / 2 by ring]
  refine ⟨hshift, fun σ x hσ hx => (kernel_eq_mellinInv d M σ x) ▸ kernel_nonneg' hd hM hx hσ, ?_⟩
  intro ψ H c φ σ hσ hc hφc hφ
  have hφ0 : ∀ n, 0 ≤ φ n := fun n => (norm_nonneg _).trans (hφc n)
  have hφsum : Summable fun n => ‖LSeries.term (fun n => (φ n : ℂ)) σ n‖ := hφ.norm
  have hcsum : Summable fun n => ‖LSeries.term c σ n‖ := by
    refine hφsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    simp only [LSeries.norm_term_eq, norm_real, Real.norm_of_nonneg (hφ0 n)]
    split_ifs
    · exact le_rfl
    · gcongr; exact hφc n
  -- Both sides as series over `n`.
  have hJ : oesterleIntegral d M ψ H (σ + 1 / 2) = ∑' n, c n * kernel d M σ n := by
    rw [hshift, ← lineIntegral_eq_tsum hd hM hσ c hcsum]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← hc t]
    ring
  rw [hJ, lineIntegral_eq_tsum hd hM hσ _ hφsum]
  set C := (1 / (2 * Real.pi)) * ∫ t, ‖kernelIntegrand d M σ 1 t‖
  have hKre : ∀ n : ℕ, ‖kernel d M σ n‖ = (kernel d M σ n).re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [kernel_zero d M σ (by linarith)]
    have h0 := kernel_nonneg' hd hM (Nat.cast_pos.2 hn) hσ
    rw [Complex.nonneg_iff] at h0
    rw [← Complex.re_add_im (kernel d M σ n), ← h0.2]
    simp [abs_of_nonneg h0.1]
  have hsumφK : Summable fun n => (φ n : ℂ) * kernel d M σ n :=
    Summable.of_norm_bounded (hφsum.mul_right C) fun n =>
      norm_mul_kernel_le hσ (fun n => (φ n : ℂ)) n
  have hsumcK : Summable fun n => ‖c n * kernel d M σ n‖ :=
    (hcsum.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
      norm_mul_kernel_le hσ c n
  have hKim : ∀ n : ℕ, (kernel d M σ n).im = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [kernel_zero d M σ (by linarith)]
    exact ((Complex.nonneg_iff.1 (kernel_nonneg' hd hM (Nat.cast_pos.2 hn) hσ)).2).symm
  rw [Complex.le_def, ofReal_re, ofReal_im, Complex.im_tsum hsumφK]
  refine ⟨?_, by simp [hKim]⟩
  calc ‖∑' n, c n * kernel d M σ n‖ ≤ ∑' n, ‖c n * kernel d M σ n‖ :=
        norm_tsum_le_tsum_norm hsumcK
    _ ≤ ∑' n, ((φ n : ℂ) * kernel d M σ n).re := by
        refine hsumcK.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsumφK)
        rw [norm_mul, hKre, re_ofReal_mul]
        exact mul_le_mul_of_nonneg_right (hφc n) (by rw [← hKre]; exact norm_nonneg _)
    _ = (∑' n, (φ n : ℂ) * kernel d M σ n).re := (Complex.re_tsum hsumφK).symm

end MetaMathlibExt
