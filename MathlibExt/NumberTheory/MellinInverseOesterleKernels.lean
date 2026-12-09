/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.Pi
import MathlibExt.Analysis.MellinInverseProductOfTransforms

/-!
# Inverse Mellin transforms of Oesterlé's kernels times transforms of positive measures

Let `σ > 1` and let `G` be one of the kernels of Oesterlé's (3.4.7), (3.4.8) and (3.4.9):
`G(s) = s^2 / (s - 1 / 2)^5`, `G(s) = (s / (s - 1)) / (s - 1 / 2)^3` or
`G(s) = (s / (s - 1))^2 / (s - 1 / 2)^3`. For positive measures `μ_j` on `(0, ∞)` with
`∫ t^{-σ} dμ_j(t) < ∞`, put `μ̂_j(s) = ∫ t^{-s} dμ_j(t)` on `Re s = σ` and
`H(x) = mellinInv σ G x`. Then `y ↦ G(σ + iy)` is integrable on `ℝ`, and for every `x > 0`
the inverse Mellin integral of `(∏ j, μ̂_j) * G` converges absolutely,
`t ↦ H(x * ∏ j, t j)` is integrable for the product measure, and the inverse Mellin
integral equals the integral of this function.

## Main results

- `MetaMathlibExt.mellinInv_prod_transform_oesterle_kernels`: the statement above, with the
  measures modeled on `ℝ` and restricted to `Ioi 0`, as in
  `MetaMathlibExt.mellinInv_prod_transform_inv_sub_pow`.

## Proof

Each kernel is a combination of the pure-power kernels `(s - 1 / 2)^{-m}` with `m ≥ 2`:
the first kernel is `(s - 1 / 2)^{-3} + (s - 1 / 2)^{-4} + (1 / 4) (s - 1 / 2)^{-5}`, and
the other two are `(s - 1 / 2)^{-3}` plus multiples of `(s - 1)^{-1} (s - 1 / 2)^{-3}` and,
for the third, `(s - 1)^{-2} (s - 1 / 2)^{-3}`. The pure-power pieces are integrable on the
line by `MetaMathlibExt.MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical`; the
mixed pieces are bounded by multiples of `(s - 1 / 2)^{-3}` using `σ - 1 ≤ ‖σ + iy - 1‖`.
For a general vertically integrable kernel the Fubini computation of
`MetaMathlibExt.mellinInv_prod_transform_inv_sub_pow` applies verbatim.

## Source

Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*,
Séminaire Bourbaki, exposé 631, Astérisque 121–122 (1985), §3.3, Lemme 2 (p. 315),
for the pure-power kernel; §3.4, proof of Proposition 1 (p. 317), for the Fubini
applications of (3.4.7)–(3.4.9). The formulation for arbitrary admissible measures and
all three kernels is the statement of this task, not the statement of Lemme 2.
-/

namespace MetaMathlibExt

@[expose] public section

open Complex MeasureTheory Set
open MellinInversePowerOfLinear MellinInverseProductOfTransforms

-- The real cast of `1 / 2` is the complex `1 / 2`.
private theorem ofReal_half_eq : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num

-- On the line `Re s = σ > 1`, `s - 1 / 2 ≠ 0`.
private theorem line_sub_half_ne {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    (σ : ℂ) + y * I - 1 / 2 ≠ 0 := by
  have hre : (((σ : ℂ) + y * I - 1 / 2).re = σ - 1 / 2) := by simp
  intro hz
  rw [hz] at hre
  simp at hre
  linarith

-- On the line `Re s = σ > 1`, `s - 1 ≠ 0`.
private theorem line_sub_one_ne {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    (σ : ℂ) + y * I - 1 ≠ 0 := by
  have hre : (((σ : ℂ) + y * I - 1).re = σ - 1) := by simp
  intro hz
  rw [hz] at hre
  simp at hre
  linarith

-- The pure-power kernels `(s - 1 / 2)^{-m}`, `m ≥ 2`, are integrable on `Re s = σ > 1`.
private theorem integrable_line_inv_pow_half {σ : ℝ} {m : ℕ} (hm : 2 ≤ m) (hσ : 1 < σ) :
    Integrable (fun y : ℝ => ((((σ : ℂ) + y * I - 1 / 2) ^ m)⁻¹)) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) from ofReal_half_eq.symm]
  exact integrable_inv_sub_pow_vertical hm (show (1 / 2 : ℝ) < σ by linarith)

-- The mixed piece `(s - 1)^{-1} (s - 1 / 2)^{-3}` is integrable on `Re s = σ > 1`,
-- bounded by `(σ - 1)^{-1}` times `(s - 1 / 2)^{-3}`.
private theorem integrable_line_inv_one_mul_pow_half {σ : ℝ} (hσ : 1 < σ) :
    Integrable
      (fun y : ℝ => (((σ : ℂ) + y * I - 1)⁻¹ * ((((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹))) := by
  have hK := integrable_line_inv_pow_half (m := 3) (by norm_num) hσ
  have hpos : (0 : ℝ) < σ - 1 := by linarith
  refine (hK.norm.const_mul (σ - 1)⁻¹).mono'
    ((by fun_prop : Measurable
      (fun y : ℝ => (((σ : ℂ) + y * I - 1)⁻¹ *
        ((((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹)))).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  have hre : (((σ : ℂ) + y * I - 1).re = σ - 1) := by simp
  have hle : σ - 1 ≤ ‖(σ : ℂ) + y * I - 1‖ := by
    calc σ - 1 = |σ - 1| := (abs_of_pos hpos).symm
      _ = |(((σ : ℂ) + y * I - 1).re)| := by rw [hre]
      _ ≤ ‖(σ : ℂ) + y * I - 1‖ := abs_re_le_norm _
  simp only [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) (by positivity)

-- The mixed piece `(s - 1)^{-2} (s - 1 / 2)^{-3}` is integrable on `Re s = σ > 1`,
-- bounded by `((σ - 1)^2)^{-1}` times `(s - 1 / 2)^{-3}`.
private theorem integrable_line_invSq_one_mul_pow_half {σ : ℝ} (hσ : 1 < σ) :
    Integrable
      (fun y : ℝ =>
        (((((σ : ℂ) + y * I - 1) ^ 2)⁻¹) * ((((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹))) := by
  have hK := integrable_line_inv_pow_half (m := 3) (by norm_num) hσ
  have hpos : (0 : ℝ) < σ - 1 := by linarith
  have hpos2 : (0 : ℝ) < (σ - 1) ^ 2 := by positivity
  refine (hK.norm.const_mul ((σ - 1) ^ 2)⁻¹).mono'
    ((by fun_prop : Measurable
      (fun y : ℝ =>
        (((((σ : ℂ) + y * I - 1) ^ 2)⁻¹) *
          ((((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹)))).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  have hre : (((σ : ℂ) + y * I - 1).re = σ - 1) := by simp
  have hle : σ - 1 ≤ ‖(σ : ℂ) + y * I - 1‖ := by
    calc σ - 1 = |σ - 1| := (abs_of_pos hpos).symm
      _ = |(((σ : ℂ) + y * I - 1).re)| := by rw [hre]
      _ ≤ ‖(σ : ℂ) + y * I - 1‖ := abs_re_le_norm _
  have hle2 : (σ - 1) ^ 2 ≤ ‖(σ : ℂ) + y * I - 1‖ ^ 2 := pow_le_pow_left₀ hpos.le hle 2
  simp only [norm_mul, norm_inv, norm_pow]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos2 hle2) (by positivity)

-- The first kernel as a combination of pure powers: `s^2 = (s - 1/2)^2 + (s - 1/2) + 1/4`.
private theorem oesterle_kernel_one_eq {s : ℂ} (hne : s - 1 / 2 ≠ 0) :
    s ^ 2 / (s - 1 / 2) ^ 5 =
      ((s - 1 / 2) ^ 3)⁻¹ + (((s - 1 / 2) ^ 4)⁻¹ + (1 / 4) * (((s - 1 / 2) ^ 5)⁻¹)) := by
  have h3 : ((s - 1 / 2) ^ 3) ≠ 0 := pow_ne_zero 3 hne
  have h4 : ((s - 1 / 2) ^ 4) ≠ 0 := pow_ne_zero 4 hne
  have h5 : ((s - 1 / 2) ^ 5) ≠ 0 := pow_ne_zero 5 hne
  field_simp
  ring

-- The second kernel: `s / (s - 1) = 1 + (s - 1)^{-1}` times `(s - 1 / 2)^{-3}`.
private theorem oesterle_kernel_two_eq {s : ℂ} (hne1 : s - 1 ≠ 0) (hneh : s - 1 / 2 ≠ 0) :
    (s / (s - 1)) / (s - 1 / 2) ^ 3 =
      ((s - 1 / 2) ^ 3)⁻¹ + ((s - 1)⁻¹ * (((s - 1 / 2) ^ 3)⁻¹)) := by
  have h3 : ((s - 1 / 2) ^ 3) ≠ 0 := pow_ne_zero 3 hneh
  field_simp
  ring

-- The third kernel: `(s / (s - 1))^2 = 1 + 2 (s - 1)^{-1} + (s - 1)^{-2}` times
-- `(s - 1 / 2)^{-3}`.
private theorem oesterle_kernel_three_eq {s : ℂ} (hne1 : s - 1 ≠ 0) (hneh : s - 1 / 2 ≠ 0) :
    (s / (s - 1)) ^ 2 / (s - 1 / 2) ^ 3 =
      ((s - 1 / 2) ^ 3)⁻¹ +
        (2 * ((s - 1)⁻¹ * (((s - 1 / 2) ^ 3)⁻¹)) + (((s - 1) ^ 2)⁻¹ * (((s - 1 / 2) ^ 3)⁻¹))) := by
  have h3 : ((s - 1 / 2) ^ 3) ≠ 0 := pow_ne_zero 3 hneh
  have hv2 : ((s - 1) ^ 2) ≠ 0 := pow_ne_zero 2 hne1
  field_simp
  ring

-- The first kernel is integrable on `Re s = σ > 1`.
private theorem integrable_oesterle_one {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun y : ℝ => ((σ : ℂ) + y * I) ^ 2 / (((σ : ℂ) + y * I - 1 / 2) ^ 5)) := by
  refine ((integrable_line_inv_pow_half (m := 3) (by norm_num) hσ).add
    ((integrable_line_inv_pow_half (m := 4) (by norm_num) hσ).add
      ((integrable_line_inv_pow_half (m := 5) (by norm_num) hσ).const_mul (1 / 4)))).congr
    (ae_of_all _ fun y => ?_)
  exact (oesterle_kernel_one_eq (line_sub_half_ne hσ y)).symm

-- The second kernel is integrable on `Re s = σ > 1`.
private theorem integrable_oesterle_two {σ : ℝ} (hσ : 1 < σ) :
    Integrable
      (fun y : ℝ =>
        ((((σ : ℂ) + y * I) / (((σ : ℂ) + y * I) - 1)) / ((((σ : ℂ) + y * I) - 1 / 2) ^ 3))) := by
  refine ((integrable_line_inv_pow_half (m := 3) (by norm_num) hσ).add
    (integrable_line_inv_one_mul_pow_half hσ)).congr (ae_of_all _ fun y => ?_)
  exact (oesterle_kernel_two_eq (line_sub_one_ne hσ y) (line_sub_half_ne hσ y)).symm

-- The third kernel is integrable on `Re s = σ > 1`.
private theorem integrable_oesterle_three {σ : ℝ} (hσ : 1 < σ) :
    Integrable
      (fun y : ℝ =>
        ((((σ : ℂ) + y * I) / (((σ : ℂ) + y * I) - 1)) ^ 2 /
          ((((σ : ℂ) + y * I) - 1 / 2) ^ 3))) := by
  refine ((integrable_line_inv_pow_half (m := 3) (by norm_num) hσ).add
    (((integrable_line_inv_one_mul_pow_half hσ).const_mul 2).add
      (integrable_line_invSq_one_mul_pow_half hσ))).congr (ae_of_all _ fun y => ?_)
  exact (oesterle_kernel_three_eq (line_sub_one_ne hσ y) (line_sub_half_ne hσ y)).symm

-- The kernels are strongly measurable on `Re s = σ`.
private theorem stronglyMeasurable_oesterle_one (σ : ℝ) :
    StronglyMeasurable
      (fun y : ℝ => ((σ : ℂ) + y * I) ^ 2 / (((σ : ℂ) + y * I - 1 / 2) ^ 5)) := by
  fun_prop

private theorem stronglyMeasurable_oesterle_two (σ : ℝ) :
    StronglyMeasurable
      (fun y : ℝ =>
        ((((σ : ℂ) + y * I) / (((σ : ℂ) + y * I) - 1)) / ((((σ : ℂ) + y * I) - 1 / 2) ^ 3))) := by
  fun_prop

private theorem stronglyMeasurable_oesterle_three (σ : ℝ) :
    StronglyMeasurable
      (fun y : ℝ =>
        ((((σ : ℂ) + y * I) / (((σ : ℂ) + y * I) - 1)) ^ 2 /
          ((((σ : ℂ) + y * I) - 1 / 2) ^ 3))) := by
  fun_prop

-- For a general vertically integrable kernel, the inverse Mellin integral of the product
-- of the transforms times the kernel converges absolutely and equals the integral of the
-- kernel's inverse Mellin transform over the product measure. This replays the Fubini
-- computation of `mellinInv_prod_transform_inv_sub_pow`.
private theorem mellinInv_prod_transform_general {K : ℂ → ℂ} {σ : ℝ} {r : ℕ}
    (μ : Fin r → Measure ℝ)
    (hKmeas : StronglyMeasurable (fun y : ℝ => K ((σ : ℂ) + y * I)))
    (hKint : Integrable (fun y : ℝ => K ((σ : ℂ) + y * I)))
    (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ j)) :
    (∀ x : ℝ, 0 < x →
        Integrable (fun y : ℝ => (x : ℂ) ^ (-((σ : ℂ) + y * I)) •
          ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) *
            K ((σ : ℂ) + y * I)))) ∧
      (∀ x : ℝ, 0 < x →
        Integrable (fun t => mellinInv σ K (x * ∏ j, t j))
            (Measure.pi (fun j => (μ j).restrict (Ioi 0))) ∧
          mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * K s) x =
            ∫ t, mellinInv σ K (x * ∏ j, t j)
              ∂Measure.pi (fun j => (μ j).restrict (Ioi 0))) := by
  set ν : Fin r → Measure ℝ := fun j => (μ j).restrict (Ioi 0) with hν
  have : ∀ j, SigmaFinite (ν j) := fun j => sigmaFinite_restrict_Ioi_of_integrableOn_rpow (hμ j)
  set P : Measure (Fin r → ℝ) := Measure.pi ν with hP
  set Iv : ℝ → ℂ := fun z => mellinInv σ K z with hIv
  set J : ℝ → ℂ := fun x =>
    mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * K s) x with hJ
  have hposP : ∀ᵐ t ∂P, ∀ j, 0 < t j := by
    rw [ae_all_iff]
    exact fun j => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  set F : ℝ → ℝ × (Fin r → ℝ) → ℂ := fun x p =>
    (x : ℂ) ^ (-((σ : ℂ) + p.1 * I)) * (∏ j, (p.2 j : ℂ) ^ (-((σ : ℂ) + p.1 * I))) *
      K ((σ : ℂ) + p.1 * I) with hF
  have hFint : ∀ x : ℝ, 0 < x → Integrable (F x) ((volume : Measure ℝ).prod P) := by
    intro x hx
    have h1 : Integrable (fun y : ℝ => x ^ (-σ) * ‖K ((σ : ℂ) + y * I)‖) :=
      hKint.norm.const_mul _
    have h2 : Integrable (fun t : Fin r → ℝ => ∏ j, t j ^ (-σ)) P :=
      Integrable.fintype_prod (f := fun _ t => t ^ (-σ)) fun j => hμ j
    have hFmeas : AEStronglyMeasurable (F x) ((volume : Measure ℝ).prod P) := by
      have h1m : AEStronglyMeasurable
          (fun p : ℝ × (Fin r → ℝ) =>
            (x : ℂ) ^ (-((σ : ℂ) + p.1 * I)) * ∏ j, (p.2 j : ℂ) ^ (-((σ : ℂ) + p.1 * I)))
          ((volume : Measure ℝ).prod P) := by fun_prop
      have h2m : AEStronglyMeasurable (fun p : ℝ × (Fin r → ℝ) => K ((σ : ℂ) + p.1 * I))
          ((volume : Measure ℝ).prod P) :=
        (hKmeas.comp_measurable measurable_fst).aestronglyMeasurable
      exact h1m.mul h2m
    refine (h1.mul_prod h2).mono' hFmeas ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd).ae hposP] with p hp
    rw [hF]
    simp only [norm_mul, norm_prod, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_cpow_eq_rpow_re_of_pos (hp _)]
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hline : ∀ x : ℝ, ∀ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + y * I)) •
      ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) *
        K ((σ : ℂ) + y * I)) = ∫ t, F x (y, t) ∂P := by
    intro x y
    have hprod : (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) =
        ∫ t, ∏ j, (t j : ℂ) ^ (-((σ : ℂ) + y * I)) ∂P :=
      (integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := ν)
        (fun _ (t : ℝ) => (t : ℂ) ^ (-((σ : ℂ) + y * I)))).symm
    rw [hprod, hF, smul_eq_mul]
    simp only
    rw [integral_mul_const, integral_const_mul, mul_assoc]
  have hsec : ∀ x : ℝ, 0 < x → ∀ t : Fin r → ℝ, (∀ j, 0 < t j) →
      (1 / (2 * Real.pi) : ℝ) • ∫ y, F x (y, t) = Iv (x * ∏ j, t j) := by
    intro x hx t ht
    simp only [hIv, mellinInv]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [hF, smul_eq_mul, ofReal_mul,
      mul_cpow_ofReal_nonneg hx.le (Finset.prod_nonneg fun j _ => (ht j).le),
      ofReal_prod_cpow _ t (fun j => (ht j).le)]
  have hformula : ∀ x : ℝ, 0 < x → J x = ∫ t, Iv (x * ∏ j, t j) ∂P := by
    intro x hx
    have hswap := integral_integral_swap (f := fun y t => F x (y, t)) (hFint x hx)
    simp only [hJ, mellinInv, hline x]
    rw [hswap, ← integral_smul]
    exact integral_congr_ae (hposP.mono fun t ht => hsec x hx t ht)
  have hKint : ∀ x : ℝ, 0 < x → Integrable (fun t => Iv (x * ∏ j, t j)) P := by
    intro x hx
    have h := ((hFint x hx).swap.integral_prod_left).smul (1 / (2 * Real.pi) : ℝ)
    exact h.congr (hposP.mono fun t ht => hsec x hx t ht)
  refine ⟨fun x hx => ?_, fun x hx => ⟨hKint x hx, hformula x hx⟩⟩
  · simp only [hline x]
    exact (hFint x hx).integral_prod_left

/-- **Inverse Mellin transforms of Oesterlé's kernels times transforms of positive measures.**
Let `σ > 1` and let `G(s)` be one of `s² / (s - 1/2)⁵`,
`(s / (s - 1)) / (s - 1/2)³`, or `(s / (s - 1))² / (s - 1/2)³`.
For positive measures `μ_j` on `(0, ∞)` with integrable `t ↦ t^{-σ}`, put
`μ̂_j(s) = ∫ t^{-s} dμ_j(t)` and `H(x) = mellinInv σ G x`.
Then `y ↦ G(σ + iy)` is integrable. For every `x > 0`, the inverse Mellin integral
of `(∏ j, μ̂_j) * G` converges absolutely, `t ↦ H(x * ∏ j, t j)` is integrable
for the product measure, and the inverse Mellin integral equals the integral of this function.

The measures are modeled on `ℝ` and restricted to `Ioi 0`, as in
`mellinInv_prod_transform_inv_sub_pow`. No additional σ-finiteness hypothesis is needed.
Mathlib's `mellinInv` includes the factor `1 / (2 * π)`.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*,
Séminaire Bourbaki, exposé 631, Astérisque 121–122 (1985), §3.3, Lemme 2 (p. 315),
for the pure-power kernel; §3.4, proof of Proposition 1 (p. 317), for the Fubini
applications of (3.4.7)–(3.4.9). The formulation for arbitrary admissible measures and
all three kernels is the statement of this task, not the statement of Lemme 2. -/
public theorem mellinInv_prod_transform_oesterle_kernels {σ : ℝ} (hσ : 1 < σ)
    (G : ℂ → ℂ)
    (hG : G = (fun s : ℂ => s ^ 2 / (s - 1 / 2) ^ 5) ∨
      G = (fun s : ℂ => (s / (s - 1)) / (s - 1 / 2) ^ 3) ∨
      G = (fun s : ℂ => (s / (s - 1)) ^ 2 / (s - 1 / 2) ^ 3))
    {r : ℕ} (μ : Fin r → Measure ℝ)
    (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ j)) :
    Integrable (fun y : ℝ => G ((σ : ℂ) + y * I)) ∧
      (∀ x : ℝ, 0 < x →
        Integrable (fun y : ℝ => (x : ℂ) ^ (-((σ : ℂ) + y * I)) •
          ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) *
            G ((σ : ℂ) + y * I))) ∧
        Integrable (fun t : Fin r → ℝ => mellinInv σ G (x * ∏ j, t j))
          (Measure.pi (fun j => (μ j).restrict (Ioi 0))) ∧
        mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * G s) x =
          ∫ t, mellinInv σ G (x * ∏ j, t j)
            ∂Measure.pi (fun j => (μ j).restrict (Ioi 0))) := by
  rcases hG with rfl | rfl | rfl
  · obtain ⟨habs, hform⟩ := mellinInv_prod_transform_general
      (K := fun s : ℂ => s ^ 2 / (s - 1 / 2) ^ 5) μ
      (stronglyMeasurable_oesterle_one σ) (integrable_oesterle_one hσ) hμ
    exact ⟨integrable_oesterle_one hσ, fun x hx => ⟨habs x hx, hform x hx⟩⟩
  · obtain ⟨habs, hform⟩ := mellinInv_prod_transform_general
      (K := fun s : ℂ => (s / (s - 1)) / (s - 1 / 2) ^ 3) μ
      (stronglyMeasurable_oesterle_two σ) (integrable_oesterle_two hσ) hμ
    exact ⟨integrable_oesterle_two hσ, fun x hx => ⟨habs x hx, hform x hx⟩⟩
  · obtain ⟨habs, hform⟩ := mellinInv_prod_transform_general
      (K := fun s : ℂ => (s / (s - 1)) ^ 2 / (s - 1 / 2) ^ 3) μ
      (stronglyMeasurable_oesterle_three σ) (integrable_oesterle_three hσ) hμ
    exact ⟨integrable_oesterle_three hσ, fun x hx => ⟨habs x hx, hform x hx⟩⟩

end

end MetaMathlibExt
