/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Fisher

/-! # Tails of the Fisher integrand

A restricted-set version of the Cauchy–Schwarz bound for the Fisher integrand: on a set `T` of
sample values, split the exponential variable `s` at `S` and bound the joint integrand pointwise
for small `s`, and globally for large `s`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.GevCore

variable {lam ξ σ μ : ℝ}

theorem tail_lintegral_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) {T : Set ℝ} (hT : MeasurableSet T) (S : ℝ) (b1 : ℝ → ℝ → ℝ)
    (hb1 : ∀ s, 0 ≤ s → s ≤ S → ∀ x ∈ T, sc ξ σ μ p x s ≤ b1 x s) :
    ∫⁻ x in T, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) ≤
      (∫⁻ s in Set.Iic S, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * b1 x s)) +
      ∫⁻ s in Set.Ioi S, ENNReal.ofReal (exponentialPDFReal lam s *
        ((4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2)) := by
  have hjm : Measurable (Function.uncurry fun (x : ℝ) (s : ℝ) =>
      ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)) := by
    have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * sc ξ σ μ p z.1 z.2) :=
      ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_sc_prod hξ p)
    exact this.ennreal_ofReal
  have hw0 : ∀ s, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  calc ∫⁻ x in T, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x)
      ≤ ∫⁻ x in T, ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
        lintegral_mono (cs_family hξ hξ1 hσ hlam hp)
    _ = ∫⁻ s, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
        lintegral_lintegral_swap hjm.aemeasurable
    _ = (∫⁻ s in Set.Iic S, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)) +
        ∫⁻ s in Set.Ioi S, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
            by
        rw [← lintegral_add_compl _ (measurableSet_Iic (a := S))]
        rw [Set.compl_Iic]
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · refine setLIntegral_mono' measurableSet_Iic fun s hs => ?_
          refine lintegral_mono_ae ?_
          refine (ae_restrict_iff' hT).2 (Eventually.of_forall fun x hx => ?_)
          by_cases h0 : 0 ≤ s
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb1 s h0 hs x hx) (hw0 s))
          · have : exponentialPDFReal lam s = 0 := by
              rw [exponentialPDFReal_eq, ite_eq_right h0]
            simp [this]
        · refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          exact (setLIntegral_le_lintegral T _).trans (lintegral_x_sc_le hξ hξ1 hσ hlam hp s)


theorem tail_lintegral_le' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) {T : Set ℝ} (hT : MeasurableSet T) (b1 : ℝ → ℝ → ℝ)
    (hb1 : ∀ s, 0 ≤ s → ∀ x ∈ T, sc ξ σ μ p x s ≤ b1 x s) :
    ∫⁻ x in T, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) ≤
      ∫⁻ s, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * b1 x s) := by
  have hjm : Measurable (Function.uncurry fun (x : ℝ) (s : ℝ) =>
      ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)) := by
    have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * sc ξ σ μ p z.1 z.2) :=
      ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_sc_prod hξ p)
    exact this.ennreal_ofReal
  have hw0 : ∀ s, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  calc ∫⁻ x in T, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x)
      ≤ ∫⁻ x in T, ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
        lintegral_mono (cs_family hξ hξ1 hσ hlam hp)
    _ = ∫⁻ s, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
        lintegral_lintegral_swap hjm.aemeasurable
    _ ≤ _ := by
        refine lintegral_mono fun s => ?_
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' hT).2 (Eventually.of_forall fun x hx => ?_)
        by_cases h0 : 0 ≤ s
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb1 s h0 x hx) (hw0 s))
        · have : exponentialPDFReal lam s = 0 := by
            rw [exponentialPDFReal_eq, ite_eq_right h0]
          simp [this]

end Domains.Biology.ShapeConformationalRatio.GevCore
