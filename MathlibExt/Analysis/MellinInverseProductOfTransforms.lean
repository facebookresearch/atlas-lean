/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInversePowerOfLinearConvex
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Inverse Mellin transforms of products of transforms of positive measures

Let `m ≥ 2` be an integer, `a < σ` real numbers, and `μ_1, …, μ_r` positive measures on `(0, ∞)`
with `∫ t^{-σ} dμ_j(t) < ∞`. Put `μ̂_j(s) = ∫ t^{-s} dμ_j(t)` on `Re s = σ` and
$$J(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} \hat\mu_1(s)\cdots\hat\mu_r(s)\,x^{-s}(s-a)^{-m}
  \,\frac{ds}{2\pi i}.$$
Then this integral converges absolutely, `J(x) = ∫ I(x t_1 ⋯ t_r) dμ_1(t_1) ⋯ dμ_r(t_r)`, where `I`
is the inverse Mellin transform of `(s - a)^{-m}`, `J(x) ≥ 0`, and for `a ≥ 0` the function `J` is
decreasing and convex on `(0, ∞)`. This is Oesterlé's Lemme 2 of §3.3.
The formula holds with `(s - a)^{-m}` replaced by any kernel `G` integrable on the line
(`MetaMathlibExt.mellinInv_prod_transform_mul`).

The measures are measures `μ j` on `ℝ` restricted to `Ioi 0`, and `J(x)` is Mathlib's
`mellinInv σ (fun s => (∏ j, μ̂ j s) * ((s - a) ^ m)⁻¹) x`.

## Proof

Each restricted measure is σ-finite, since `t^{-σ}` is positive and integrable on `(0, ∞)`. The
integrand `(s, t) ↦ x^{-s} ∏_j t_j^{-s} (s - a)^{-m}` has norm `x^{-σ} |s - a|^{-m} ∏_j t_j^{-σ}`,
integrable for the product of Lebesgue measure on the line and the `μ_j`; exchanging the integrals
(Fubini) gives the formula. The other properties pass from `I` (Lemme 1) to the integral.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 2 (p. 315).
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set
open scoped ComplexOrder

-- A measure on `ℝ` whose restriction to `(0, ∞)` integrates `t^{-σ}` is σ-finite there.
theorem sigmaFinite_restrict_Ioi_of_integrableOn_rpow {μ : Measure ℝ} {σ : ℝ}
    (hμ : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) μ) : SigmaFinite (μ.restrict (Ioi 0)) := by
  set ν := μ.restrict (Ioi 0)
  set g : ℝ → ENNReal := fun t => ENNReal.ofReal (t ^ (-σ))
  have hg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
  have hpos : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have : IsFiniteMeasure (ν.withDensity g) :=
    isFiniteMeasure_withDensity (Integrable.lintegral_lt_top hμ).ne
  have hne : ∀ᵐ t ∂ν, g t ≠ 0 ∧ g t ≠ ⊤ := hpos.mono fun t ht =>
    ⟨ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _) |>.ne', ENNReal.ofReal_ne_top⟩
  have heq : (ν.withDensity g).withDensity (fun t => (g t)⁻¹) = ν :=
    withDensity_inv_same hg (hne.mono fun _ h => h.1) (hne.mono fun _ h => h.2)
  have htop : ∀ᵐ t ∂(ν.withDensity g), (g t)⁻¹ ≠ ⊤ :=
    (withDensity_absolutelyContinuous ν g).ae_le
      (hne.mono fun t ht => by simpa using ht.1)
  rw [← heq]
  exact SigmaFinite.withDensity_of_ne_top htop

namespace MellinInverseProductOfTransforms

-- `(∏ t_j)^z = ∏ t_j^z` for nonnegative reals `t_j`.
private theorem ofReal_prod_cpow {ι : Type*} (s : Finset ι) (t : ι → ℝ) (ht : ∀ j, 0 ≤ t j)
    (z : ℂ) : ((∏ j ∈ s, t j : ℝ) : ℂ) ^ z = ∏ j ∈ s, (t j : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, ofReal_mul,
      mul_cpow_ofReal_nonneg (ht j) (Finset.prod_nonneg fun i _ => ht i), ih]

end MellinInverseProductOfTransforms

open MellinInverseProductOfTransforms MellinInversePowerOfLinear

/-- **Inverse Mellin transforms of products of transforms of positive measures.** Let `m ≥ 2` be
an integer, let `a < σ` be real numbers, and let `μ_1, …, μ_r` be positive measures on `(0, ∞)`
with `∫ t^{-σ} dμ_j(t) < ∞` for each `j`. For `Re s = σ` put `μ̂_j(s) = ∫ t^{-s} dμ_j(t)`, and for
`x > 0`
$$J(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} \hat\mu_1(s)\cdots\hat\mu_r(s)\,x^{-s}(s-a)^{-m}
  \,\frac{ds}{2\pi i}.$$
Then this integral converges absolutely,
$$J(x) = \int I(x t_1 \cdots t_r)\,d\mu_1(t_1)\cdots d\mu_r(t_r),$$
where `I` is the inverse Mellin transform of `(s - a)^{-m}`, `J(x) ≥ 0` for every `x > 0`, and, if
`a ≥ 0`, `J` is decreasing (non-increasing) and convex on `(0, ∞)`.

Here the `μ_j` are measures `μ j` on `ℝ` restricted to `Ioi 0`, `μ̂_j(s)` is
`∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j`, `J(x)` is Mathlib's
`mellinInv σ (fun s => (∏ j, μ̂_j s) * ((s - a) ^ m)⁻¹) x` and `I(x)` is
`mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`. The conjuncts are, in order: absolute convergence (for
each `x > 0`), the integrability of `t ↦ I(x t_1 ⋯ t_r)` for the product measure together with the
formula (for each `x > 0`), `0 ≤ J(x)` in `ComplexOrder` (so `J(x)` is real),
and, for `a ≥ 0`, monotonicity and convexity of the real part of `J` on `(0, ∞)`. Oesterlé prints
the hypothesis as the integrability of `t ↦ t^σ`; the integrability of `t ↦ t^{-σ}` is what
defines `μ̂_j` on `Re s = σ`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 2 (p. 315). -/
theorem mellinInv_prod_transform_inv_sub_pow {r m : ℕ} (hm : 2 ≤ m) {a σ : ℝ} (ha : a < σ)
    (μ : Fin r → Measure ℝ) (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ j)) :
    (∀ x : ℝ, 0 < x → Integrable (fun y : ℝ => (x : ℂ) ^ (-((σ : ℂ) + y * I)) •
        ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) *
          (((σ : ℂ) + y * I - a) ^ m)⁻¹))) ∧
      (∀ x : ℝ, 0 < x →
        Integrable (fun t => mellinInv σ (fun s => ((s - a) ^ m)⁻¹) (x * ∏ j, t j))
            (Measure.pi (fun j => (μ j).restrict (Ioi 0))) ∧
          mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * ((s - a) ^ m)⁻¹) x =
            ∫ t, mellinInv σ (fun s => ((s - a) ^ m)⁻¹) (x * ∏ j, t j)
              ∂Measure.pi (fun j => (μ j).restrict (Ioi 0))) ∧
      (∀ x : ℝ, 0 < x →
        0 ≤ mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * ((s - a) ^ m)⁻¹) x) ∧
      (0 ≤ a →
        AntitoneOn (fun x : ℝ => (mellinInv σ
          (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * ((s - a) ^ m)⁻¹) x).re) (Ioi 0) ∧
        ConvexOn ℝ (Ioi 0) (fun x : ℝ => (mellinInv σ
          (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * ((s - a) ^ m)⁻¹) x).re)) := by
  -- Notation.
  set ν : Fin r → Measure ℝ := fun j => (μ j).restrict (Ioi 0) with hν
  have : ∀ j, SigmaFinite (ν j) := fun j => sigmaFinite_restrict_Ioi_of_integrableOn_rpow (hμ j)
  set P : Measure (Fin r → ℝ) := Measure.pi ν with hP
  set Iv : ℝ → ℂ := fun z => mellinInv σ (fun s => ((s - a) ^ m)⁻¹) z with hIv
  set J : ℝ → ℂ := fun x =>
    mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * ((s - a) ^ m)⁻¹) x with hJ
  have hposP : ∀ᵐ t ∂P, ∀ j, 0 < t j := by
    rw [ae_all_iff]
    exact fun j => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  -- The integrand on the product of the line and `P`.
  set F : ℝ → ℝ × (Fin r → ℝ) → ℂ := fun x p =>
    (x : ℂ) ^ (-((σ : ℂ) + p.1 * I)) * (∏ j, (p.2 j : ℂ) ^ (-((σ : ℂ) + p.1 * I))) *
      (((σ : ℂ) + p.1 * I - a) ^ m)⁻¹ with hF
  have hFint : ∀ x : ℝ, 0 < x → Integrable (F x) ((volume : Measure ℝ).prod P) := by
    intro x hx
    have h1 : Integrable (fun y : ℝ => x ^ (-σ) * ‖(((σ : ℂ) + y * I - a) ^ m)⁻¹‖) :=
      (integrable_inv_sub_pow_vertical hm ha).norm.const_mul _
    have h2 : Integrable (fun t : Fin r → ℝ => ∏ j, t j ^ (-σ)) P :=
      Integrable.fintype_prod (f := fun _ t => t ^ (-σ)) fun j => hμ j
    refine (h1.mul_prod h2).mono' (by fun_prop) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd).ae hposP] with p hp
    rw [hF]
    simp only [norm_mul, norm_prod, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_cpow_eq_rpow_re_of_pos (hp _)]
    simp [mul_comm, mul_left_comm, mul_assoc]
  -- The line integrand is the `P`-integral of `F`.
  have hline : ∀ x : ℝ, ∀ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + y * I)) •
      ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) *
        (((σ : ℂ) + y * I - a) ^ m)⁻¹) = ∫ t, F x (y, t) ∂P := by
    intro x y
    have hprod : (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) =
        ∫ t, ∏ j, (t j : ℂ) ^ (-((σ : ℂ) + y * I)) ∂P :=
      (integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := ν)
        (fun _ (t : ℝ) => (t : ℂ) ^ (-((σ : ℂ) + y * I)))).symm
    rw [hprod, hF, smul_eq_mul]
    simp only
    rw [integral_mul_const, integral_const_mul, mul_assoc]
  have hcpow : ∀ x : ℝ, 0 < x → ∀ t : Fin r → ℝ, (∀ j, 0 < t j) → ∀ y : ℝ,
      F x (y, t) = ((x * ∏ j, t j : ℝ) : ℂ) ^ (-((σ : ℂ) + y * I)) •
        (((σ : ℂ) + y * I - a) ^ m)⁻¹ := by
    intro x hx t ht y
    rw [hF, smul_eq_mul, ofReal_mul,
      mul_cpow_ofReal_nonneg hx.le (Finset.prod_nonneg fun j _ => (ht j).le),
      ofReal_prod_cpow _ t (fun j => (ht j).le)]
  have hformula : ∀ x : ℝ, 0 < x → J x = ∫ t, Iv (x * ∏ j, t j) ∂P := by
    intro x hx
    have hswap := integral_integral_swap (f := fun y t => F x (y, t)) (hFint x hx)
    simp only [hJ, mellinInv, hline x]
    rw [hswap, ← integral_smul]
    refine integral_congr_ae (hposP.mono fun t ht => ?_)
    simp only [hIv, mellinInv]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => hcpow x hx t ht y)
  -- Integrability of `t ↦ I(x ∏ t_j)`.
  have hKint : ∀ x : ℝ, 0 < x → Integrable (fun t => Iv (x * ∏ j, t j)) P := by
    intro x hx
    have h := ((hFint x hx).swap.integral_prod_left).smul (1 / (2 * Real.pi) : ℝ)
    refine h.congr (hposP.mono fun t ht => ?_)
    simp only [Pi.smul_apply, Function.comp_apply, Prod.swap_prod_mk, hIv, mellinInv]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => hcpow x hx t ht y)
  -- Lemme 1 for `I`.
  obtain ⟨hInn, hIac⟩ := mellinInv_inv_sub_pow_nonneg_antitoneOn_convexOn hm ha
  have hIreal : ∀ z : ℝ, 0 < z → Iv z = ((Iv z).re : ℂ) := fun z hz =>
    Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.1 (hInn z hz)).2.symm)
  have hre : ∀ x : ℝ, 0 < x → (J x).re = ∫ t, (Iv (x * ∏ j, t j)).re ∂P := fun x hx => by
    have h := integral_re (hKint x hx)
    simp only [RCLike.re_to_complex] at h
    rw [hformula x hx, h]
  have hKre : ∀ x : ℝ, 0 < x → Integrable (fun t => (Iv (x * ∏ j, t j)).re) P :=
    fun x hx => by simpa using (hKint x hx).re
  have hmulpos : ∀ x : ℝ, 0 < x → ∀ t : Fin r → ℝ, (∀ j, 0 < t j) → 0 < x * ∏ j, t j :=
    fun x hx t ht => mul_pos hx (Finset.prod_pos fun j _ => ht j)
  refine ⟨fun x hx => ?_, fun x hx => ⟨hKint x hx, hformula x hx⟩, fun x hx => ?_,
    fun ha0 => ⟨?_, ?_⟩⟩
  · simp only [hline x]
    exact (hFint x hx).integral_prod_left
  · have him : (J x).im = 0 := by
      have h := integral_im (hKint x hx)
      simp only [RCLike.im_to_complex] at h
      rw [hformula x hx, ← h]
      refine integral_eq_zero_of_ae (hposP.mono fun t ht => ?_)
      simp only [Pi.zero_apply]
      rw [hIreal _ (hmulpos x hx t ht)]
      simp
    have hre0 : 0 ≤ (J x).re := by
      rw [hre x hx]
      exact integral_nonneg_of_ae (hposP.mono fun t ht =>
        (Complex.nonneg_iff.1 (hInn _ (hmulpos x hx t ht))).1)
    exact Complex.nonneg_iff.2 ⟨hre0, him.symm⟩
  · intro x hx y hy hxy
    change (J y).re ≤ (J x).re
    rw [hre x hx, hre y hy]
    refine integral_mono_ae (hKre y hy) (hKre x hx) (hposP.mono fun t ht => ?_)
    have hprod : 0 < ∏ j, t j := Finset.prod_pos fun j _ => ht j
    exact (hIac ha0).1 (hmulpos x hx t ht) (hmulpos y hy t ht)
      (mul_le_mul_of_nonneg_right hxy hprod.le)
  · refine ⟨convex_Ioi 0, fun x hx y hy θ φ hθ hφ hθφ => ?_⟩
    have hxy : 0 < θ • x + φ • y := (convex_Ioi 0) hx hy hθ hφ hθφ
    change (J (θ • x + φ • y)).re ≤ θ • (J x).re + φ • (J y).re
    rw [hre x hx, hre y hy, hre _ hxy]
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hKre x hx).const_mul θ) ((hKre y hy).const_mul φ)]
    refine integral_mono_ae (hKre _ hxy)
      (((hKre x hx).const_mul θ).add ((hKre y hy).const_mul φ))
      (hposP.mono fun t ht => ?_)
    have h := (hIac ha0).2.2 (mem_Ioi.2 (hmulpos x hx t ht)) (mem_Ioi.2 (hmulpos y hy t ht))
      hθ hφ hθφ
    simp only [smul_eq_mul] at h
    beta_reduce
    rw [show (θ * x + φ * y) * ∏ j, t j = θ * (x * ∏ j, t j) + φ * (y * ∏ j, t j) by ring]
    exact h

/-- **Inverse Mellin transforms of a kernel times transforms of positive measures.** Let `σ` be
real, let `G` be a function with `t ↦ G(σ + it)` integrable on `ℝ`, and for `x > 0` let
`H(x) = ∫_σ x^{-s} G(s) ds/(2πi)`. Let `μ_1, …, μ_r` be positive measures on `(0, ∞)` with
`∫ t^{-σ} dμ_j(t) < ∞`, and put `μ̂_j(s) = ∫ t^{-s} dμ_j(t)` on `Re s = σ`. Then for every `x > 0`
the integral
$$J(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} \hat\mu_1(s)\cdots\hat\mu_r(s)\,x^{-s}G(s)
  \,\frac{ds}{2\pi i}$$
converges absolutely, `t ↦ H(x t_1 ⋯ t_r)` is integrable for `μ_1 ⊗ ⋯ ⊗ μ_r`, and
$$J(x) = \int H(x t_1 \cdots t_r)\,d\mu_1(t_1)\cdots d\mu_r(t_r).$$

Here the `μ_j` are measures `μ j` on `ℝ` restricted to `Ioi 0`, `J(x)` is Mathlib's
`mellinInv σ (fun s => (∏ j, μ̂_j s) * G s) x` and `H(x)` is `mellinInv σ G x`. This is the formula
of `MetaMathlibExt.mellinInv_prod_transform_inv_sub_pow` with `(s - a)^{-m}` replaced by `G`.

Source: recomputed; it is the formula of Oesterlé's Lemme 2 for a general kernel, J. Oesterlé,
*Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque
121–122 (1985), 309–323, §3.3, Lemme 2 (p. 315). -/
theorem mellinInv_prod_transform_mul {r : ℕ} {σ : ℝ} (G : ℂ → ℂ)
    (hG : Integrable fun y : ℝ => G ((σ : ℂ) + y * I)) (μ : Fin r → Measure ℝ)
    (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ j)) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => (x : ℂ) ^ (-((σ : ℂ) + y * I)) •
        ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) * G ((σ : ℂ) + y * I))) ∧
      Integrable (fun t => mellinInv σ G (x * ∏ j, t j))
        (Measure.pi (fun j => (μ j).restrict (Ioi 0))) ∧
      mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * G s) x =
        ∫ t, mellinInv σ G (x * ∏ j, t j) ∂Measure.pi (fun j => (μ j).restrict (Ioi 0)) := by
  set ν : Fin r → Measure ℝ := fun j => (μ j).restrict (Ioi 0) with hν
  have : ∀ j, SigmaFinite (ν j) := fun j => sigmaFinite_restrict_Ioi_of_integrableOn_rpow (hμ j)
  set P : Measure (Fin r → ℝ) := Measure.pi ν with hP
  have hposP : ∀ᵐ t ∂P, ∀ j, 0 < t j := by
    rw [ae_all_iff]
    exact fun j => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  set F : ℝ × (Fin r → ℝ) → ℂ := fun p =>
    (x : ℂ) ^ (-((σ : ℂ) + p.1 * I)) * (∏ j, (p.2 j : ℂ) ^ (-((σ : ℂ) + p.1 * I))) *
      G ((σ : ℂ) + p.1 * I) with hF
  have hGm : AEStronglyMeasurable (fun p : ℝ × (Fin r → ℝ) => G ((σ : ℂ) + p.1 * I))
      ((volume : Measure ℝ).prod P) := hG.aestronglyMeasurable.comp_fst
  have hFint : Integrable F ((volume : Measure ℝ).prod P) := by
    have h1 : Integrable (fun y : ℝ => x ^ (-σ) * ‖G ((σ : ℂ) + y * I)‖) := hG.norm.const_mul _
    have h2 : Integrable (fun t : Fin r → ℝ => ∏ j, t j ^ (-σ)) P :=
      Integrable.fintype_prod (f := fun _ t => t ^ (-σ)) fun j => hμ j
    refine (h1.mul_prod h2).mono' ?_ ?_
    · have hm1 : Measurable fun p : ℝ × (Fin r → ℝ) => (x : ℂ) ^ (-((σ : ℂ) + p.1 * I)) *
          (∏ j, (p.2 j : ℂ) ^ (-((σ : ℂ) + p.1 * I))) := by fun_prop
      exact hm1.aestronglyMeasurable.mul hGm
    · filter_upwards [(Measure.quasiMeasurePreserving_snd).ae hposP] with p hp
      rw [hF]
      simp only [norm_mul, norm_prod, Complex.norm_cpow_eq_rpow_re_of_pos hx,
        Complex.norm_cpow_eq_rpow_re_of_pos (hp _)]
      simp [mul_comm, mul_left_comm, mul_assoc]
  have hline : ∀ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + y * I)) •
      ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) * G ((σ : ℂ) + y * I)) =
      ∫ t, F (y, t) ∂P := by
    intro y
    have hprod : (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) =
        ∫ t, ∏ j, (t j : ℂ) ^ (-((σ : ℂ) + y * I)) ∂P :=
      (integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := ν)
        (fun _ (t : ℝ) => (t : ℂ) ^ (-((σ : ℂ) + y * I)))).symm
    rw [hprod, hF, smul_eq_mul]
    simp only
    rw [integral_mul_const, integral_const_mul, mul_assoc]
  have hcpow : ∀ t : Fin r → ℝ, (∀ j, 0 < t j) → ∀ y : ℝ,
      F (y, t) = ((x * ∏ j, t j : ℝ) : ℂ) ^ (-((σ : ℂ) + y * I)) • G ((σ : ℂ) + y * I) := by
    intro t ht y
    rw [hF, smul_eq_mul, ofReal_mul,
      mul_cpow_ofReal_nonneg hx.le (Finset.prod_nonneg fun j _ => (ht j).le),
      ofReal_prod_cpow _ t (fun j => (ht j).le)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hline]
    exact hFint.integral_prod_left
  · have h := (hFint.swap.integral_prod_left).smul (1 / (2 * Real.pi) : ℝ)
    refine h.congr (hposP.mono fun t ht => ?_)
    simp only [Pi.smul_apply, Function.comp_apply, Prod.swap_prod_mk, mellinInv]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => hcpow t ht y)
  · have hswap := integral_integral_swap (f := fun y t => F (y, t)) hFint
    simp only [mellinInv, hline]
    rw [hswap, ← integral_smul]
    refine integral_congr_ae (hposP.mono fun t ht => ?_)
    dsimp only
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => hcpow t ht y)

end MetaMathlibExt
