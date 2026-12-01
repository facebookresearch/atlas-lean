/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInverseProductOfTransforms
import all MathlibExt.Analysis.MellinInverseProductOfTransforms
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Inverse Mellin transforms of a kernel times transforms of positive measures

The formula of Oesterlé's Lemme 2 (`MetaMathlibExt.mellinInv_prod_transform_inv_sub_pow`) holds
with `(s - a)^{-m}` replaced by any kernel `G` integrable on the line
(`MetaMathlibExt.mellinInv_prod_transform_mul`): for positive measures `μ_1, …, μ_r` on `(0, ∞)`
with `∫ t^{-σ} dμ_j(t) < ∞` and `x > 0`,
`∫_σ μ̂_1(s) ⋯ μ̂_r(s) x^{-s} G(s) ds/(2πi) = ∫ H(x t_1 ⋯ t_r) dμ_1(t_1) ⋯ dμ_r(t_r)`, where `H` is
the inverse Mellin transform of `G`.

## Proof

The Fubini argument of Lemme 2: the integrand on the product of the line and the `μ_j` has norm
`x^{-σ} |G(s)| ∏_j t_j^{-σ}`, which is integrable, and exchanging the integrals gives the formula.
The proof uses the Lemme 2 module's private `ofReal_prod_cpow`, which it reaches with `import all`.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 2 (p. 315).
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set MellinInverseProductOfTransforms
open scoped ComplexOrder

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
