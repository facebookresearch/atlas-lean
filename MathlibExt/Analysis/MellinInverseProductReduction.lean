/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInverseProductOfTransforms
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Reduction of the product formula to one measure

In the setting of Oesterlé's Lemme 2 of §3.3
(`MetaMathlibExt.mellinInv_prod_transform_inv_sub_pow`), fix an index `j`. Then the function `J`
attached to `μ_1, …, μ_r` is the integral, over the other
measures, of the function attached to `μ_j` alone:
$$J(x) = \int K_j\Bigl(x \prod_{i \ne j} t_i\Bigr) \prod_{i \ne j} d\mu_i(t_i),
  \qquad K_j(y) = \int I(y t)\,d\mu_j(t).$$
Oesterlé uses this in the proof of his Lemme 3: "Grâce au théorème de Fubini on se ramène alors au
cas où `r` est égal à `1`".

## Proof

Split the product measure at `j` (`MeasureTheory.measurePreserving_piFinSuccAbove`) and apply
Fubini's theorem to `t ↦ I(x t_1 ⋯ t_r)`, which is integrable: `|I(z)| ≤ C z^{-σ}` from the
definition of `I`, and `∏ t_i^{-σ}` is integrable for the product measure.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, the proof of Lemme 3 (p. 316).
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set

namespace MellinInverseProductReduction

-- A measure on `ℝ` whose restriction to `(0, ∞)` integrates `t^{-σ}` is σ-finite there.
private theorem sigmaFinite_restrict_Ioi {μ : Measure ℝ} {σ : ℝ}
    (hμ : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) μ) : SigmaFinite (μ.restrict (Ioi 0)) := by
  set ν := μ.restrict (Ioi 0)
  set g : ℝ → ENNReal := fun t => ENNReal.ofReal (t ^ (-σ))
  have hg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
  have hpos : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have : IsFiniteMeasure (ν.withDensity g) :=
    isFiniteMeasure_withDensity (Integrable.lintegral_lt_top hμ).ne
  have hne : ∀ᵐ t ∂ν, g t ≠ 0 ∧ g t ≠ ⊤ := hpos.mono fun t ht =>
    ⟨ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _) |>.ne', ENNReal.ofReal_ne_top⟩
  have heq : (ν.withDensity g).withDensity g⁻¹ = ν := by
    rw [← withDensity_mul ν hg hg.inv]
    conv_rhs => rw [← withDensity_one (μ := ν)]
    refine withDensity_congr_ae (hne.mono fun t ht => ?_)
    simp [ENNReal.mul_inv_cancel ht.1 ht.2]
  have htop : ∀ᵐ t ∂(ν.withDensity g), g⁻¹ t ≠ ⊤ :=
    (withDensity_absolutelyContinuous ν g).ae_le
      (hne.mono fun t ht => by simpa using ht.1)
  rw [← heq]
  exact SigmaFinite.withDensity_of_ne_top htop

-- The inverse Mellin transform of `(s - a)^{-m}` is a measurable function of `x`.
private theorem stronglyMeasurable_mellinInv {m : ℕ} {a σ : ℝ} :
    StronglyMeasurable (fun z : ℝ => mellinInv σ (fun s => ((s - a) ^ m)⁻¹) z) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (-((σ : ℂ) + p.2 * I)) • (((σ : ℂ) + p.2 * I - a) ^ m)⁻¹) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (-((σ : ℂ) + p.2 * I)) • (((σ : ℂ) + p.2 * I - a) ^ m)⁻¹).stronglyMeasurable
  exact (h.integral_prod_right' (ν := volume)).const_smul (1 / (2 * Real.pi) : ℝ)

-- `|I(z)| ≤ C z^{-σ}` for `z > 0`, with `C = (1/2π) ∫ |σ + iy - a|^{-m} dy`.
private theorem norm_mellinInv_le {m : ℕ} {a σ z : ℝ} (hz : 0 < z) :
    ‖mellinInv σ (fun s => ((s - a) ^ m)⁻¹) z‖ ≤
      (1 / (2 * Real.pi)) * (∫ y : ℝ, ‖(((σ : ℂ) + y * I - a) ^ m)⁻¹‖) * z ^ (-σ) := by
  rw [mellinInv, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
    (by positivity)
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hz]
  simp [mul_comm]

end MellinInverseProductReduction

open MellinInverseProductReduction MellinInversePowerOfLinear

/-- **Reduction of the product formula to one measure.** Let `m ≥ 2` be an integer, let `a < σ`
be real numbers, let `I` be the inverse Mellin transform of `(s - a)^{-m}` along `Re s = σ`, and
let `μ_0, …, μ_n` be positive measures on `(0, ∞)` with `∫ t^{-σ} dμ_i(t) < ∞` for each `i`. Let
`J` be the function attached to them by the inverse Mellin transform of a product of transforms,
fix an index `j` and put `K_j(y) = ∫ I(y t) dμ_j(t)` for `y > 0`. Then, for every `x > 0`,
$$J(x) = \int K_j\Bigl(x \prod_{i \ne j} t_i\Bigr) \prod_{i \ne j} d\mu_i(t_i).$$

Here the `μ_i` are measures `μ i` on `ℝ` restricted to `Ioi 0`, `J(x)` is
`mellinInv σ (fun s => (∏ i, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ i) * ((s - a) ^ m)⁻¹) x`, `I(x)` is
`mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`, and the indices other than `j` are `j.succAbove i`
for `i : Fin n`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, the proof of Lemme 3 (p. 316): "Grâce au
théorème de Fubini on se ramène alors au cas où `r` est égal à `1`". -/
theorem mellinInv_prod_transform_eq_integral_one_measure {n m : ℕ} (hm : 2 ≤ m) {a σ : ℝ}
    (ha : a < σ) (μ : Fin (n + 1) → Measure ℝ)
    (hμ : ∀ i, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ i)) (j : Fin (n + 1)) {x : ℝ}
    (hx : 0 < x) :
    mellinInv σ (fun s => (∏ i, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ i) * ((s - a) ^ m)⁻¹) x =
      ∫ u, (∫ t in Ioi 0, mellinInv σ (fun s => ((s - a) ^ m)⁻¹) ((x * ∏ i, u i) * t) ∂μ j)
        ∂Measure.pi (fun i => (μ (j.succAbove i)).restrict (Ioi 0)) := by
  set ν : Fin (n + 1) → Measure ℝ := fun i => (μ i).restrict (Ioi 0) with hν
  have : ∀ i, SigmaFinite (ν i) := fun i => sigmaFinite_restrict_Ioi (hμ i)
  set Iv : ℝ → ℂ := fun z => mellinInv σ (fun s => ((s - a) ^ m)⁻¹) z with hIv
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have hmp := measurePreserving_piFinSuccAbove ν j
  have hsymm := hmp.symm e
  -- Integrability of `t ↦ I(x ∏ t_i)` for the product measure.
  have hposP : ∀ᵐ t ∂Measure.pi ν, ∀ i, 0 < t i := by
    rw [ae_all_iff]
    exact fun i => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  set C := (1 / (2 * Real.pi)) * (∫ y : ℝ, ‖(((σ : ℂ) + y * I - a) ^ m)⁻¹‖) with hC
  have hint : Integrable (fun t : Fin (n + 1) → ℝ => Iv (x * ∏ i, t i)) (Measure.pi ν) := by
    have h2 : Integrable (fun t : Fin (n + 1) → ℝ => ∏ i, t i ^ (-σ)) (Measure.pi ν) :=
      Integrable.fintype_prod (f := fun _ t => t ^ (-σ)) fun i => hμ i
    refine (h2.const_mul (C * x ^ (-σ))).mono'
      ((stronglyMeasurable_mellinInv.comp_measurable (by fun_prop)).aestronglyMeasurable)
      (hposP.mono fun t ht => ?_)
    have hprod : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
    refine (norm_mellinInv_le (mul_pos hx hprod)).trans (le_of_eq ?_)
    rw [Real.mul_rpow hx.le hprod.le,
      Real.finsetProd_rpow _ _ (fun i _ => (ht i).le)]
    ring
  -- Split the product measure at `j`.
  have hcomp : ∀ p : ℝ × (Fin n → ℝ),
      Iv (x * ∏ i, (e.symm p) i) = Iv ((x * ∏ i, p.2 i) * p.1) := by
    intro p
    congr 1
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rw [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
    ring
  rw [((mellinInv_prod_transform_inv_sub_pow hm ha μ hμ).2.1 x hx).2]
  rw [← hsymm.integral_comp' (fun t => Iv (x * ∏ i, t i))]
  have hint' : Integrable (fun p : ℝ × (Fin n → ℝ) => Iv ((x * ∏ i, p.2 i) * p.1))
      ((ν j).prod (Measure.pi fun i => ν (j.succAbove i))) := by
    have h := (hsymm.integrable_comp_emb e.symm.measurableEmbedding).2 hint
    simpa only [Function.comp_def, hcomp] using h
  simp only [hcomp]
  exact integral_prod_symm _ hint'

end MetaMathlibExt
