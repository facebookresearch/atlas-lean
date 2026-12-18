/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinMiettinen
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Levin's formula without confounding

In the finite strata model of the population attributable fraction, with stratum weights $P(z)$,
exposure probabilities $e(z)$ and potential risks $r_0(z)$ and $r_1(z)$, there is no confounding
when the mean $\sum_z P(z) e(z) r_0(z) / P_e$ of $r_0$ among the exposed, where
$P_e = \sum_z P(z) e(z)$, equals the risk among the unexposed. Without confounding, Levin's formula
with $P_e$ and the crude risk ratio equals the causal population attributable fraction:

* `levin_crudeRR_eq_causalPAF_of_ne_zero`: for arbitrary real stratum data, whenever the risk
  among the unexposed and the observed risk are nonzero;
* `levin_crudeRR_eq_causalPAF`: under the conditions of the finite strata model, namely positive
  weights summing to one, exposure probabilities strictly between zero and one, potential risks in
  $[0, 1]$ and a positive risk among the unexposed. It keeps the full name under which it was
  stated as a wanted result, so that its page stays linked.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.PopulationAttributableFraction

open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

variable {𝒵 : Type*} [Fintype 𝒵]

/-- **Levin's formula without confounding, for arbitrary stratum data.** Let $P$, $e$, $r_0$ and
$r_1$ be real functions on a finite set of strata $z$, with no sign, bound or normalization
conditions, and read division by zero as zero. Write $P_e = \sum_z P(z) e(z)$ for the exposure
prevalence, $R_1 = \sum_z P(z) e(z) r_1(z) / P_e$ and
$R_0 = \sum_z P(z) (1 - e(z)) r_0(z) / (1 - P_e)$ for the risks among the exposed and among the
unexposed, $RR = R_1 / R_0$ for the crude risk ratio,
$O = \sum_z P(z) (e(z) r_1(z) + (1 - e(z)) r_0(z))$ for the observed risk, and
$\mathrm{PAF} = 1 - \sum_z P(z) r_0(z) / O$ for the causal attributable fraction. If $R_0 \ne 0$,
$O \ne 0$ and there is no confounding, $\sum_z P(z) e(z) r_0(z) / P_e = R_0$, then Levin's
formula with $P_e$ and the crude risk ratio equals the causal attributable fraction:

$$\frac{P_e (RR - 1)}{1 + P_e (RR - 1)} = \mathrm{PAF}.$$

Source: derived here. -/
theorem levin_crudeRR_eq_causalPAF_of_ne_zero (pz e r₀ r₁ : 𝒵 → ℝ)
    (hunexp : riskUnexposed pz e r₀ ≠ 0) (hobs : observedRisk pz e r₀ r₁ ≠ 0)
    (hnoconf : (∑ z, pz z * e z * r₀ z) / exposurePrevalence pz e = riskUnexposed pz e r₀) :
    levin (exposurePrevalence pz e) (crudeRR pz e r₀ r₁) = causalPAF pz e r₀ r₁ := by
  have hPe : exposurePrevalence pz e ≠ 0 := by
    intro h
    rw [h, div_zero] at hnoconf
    exact hunexp hnoconf.symm
  have hPe' : 1 - exposurePrevalence pz e ≠ 0 := by
    intro h
    apply hunexp
    rw [riskUnexposed, h, div_zero]
  have hC : (∑ z, pz z * e z * r₀ z) = exposurePrevalence pz e * riskUnexposed pz e r₀ := by
    rw [← hnoconf, mul_div_cancel₀ _ hPe]
  have hB : (∑ z, pz z * (1 - e z) * r₀ z) =
      (1 - exposurePrevalence pz e) * riskUnexposed pz e r₀ := by
    rw [riskUnexposed, mul_div_cancel₀ _ hPe']
  have hA : (∑ z, pz z * e z * r₁ z) = exposurePrevalence pz e * riskExposed pz e r₁ := by
    rw [riskExposed, mul_div_cancel₀ _ hPe]
  have hO : observedRisk pz e r₀ r₁ = exposurePrevalence pz e * riskExposed pz e r₁ +
      (1 - exposurePrevalence pz e) * riskUnexposed pz e r₀ := by
    simp only [observedRisk, mul_add, ← mul_assoc, Finset.sum_add_distrib, hA, hB]
  have hT : (∑ z, pz z * r₀ z) = riskUnexposed pz e r₀ := by
    have hsplit : (∑ z, pz z * r₀ z) =
        (∑ z, pz z * e z * r₀ z) + ∑ z, pz z * (1 - e z) * r₀ z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hsplit, hC, hB]
    ring
  rw [hO] at hobs
  unfold levin causalPAF crudeRR
  rw [hO, hT]
  generalize exposurePrevalence pz e = Pe at *
  generalize riskExposed pz e r₁ = R₁ at *
  generalize riskUnexposed pz e r₀ = R₀ at *
  have hden : 1 + Pe * (R₁ / R₀ - 1) = (Pe * R₁ + (1 - Pe) * R₀) / R₀ := by
    field_simp
    ring
  rw [hden, div_div_eq_mul_div, one_sub_div hobs]
  congr 1
  field_simp
  ring

end Domains.Biology.StatisticalGenetics.PopulationAttributableFraction

namespace WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction

variable {𝒵 : Type*} [Fintype 𝒵]

-- The proof uses neither `hsum`, `hr₀'` nor `hr₁'`, which the wanted statement keeps; the general
-- form is `levin_crudeRR_eq_causalPAF_of_ne_zero`.
set_option linter.unusedVariables false in
/-- **Levin's formula without confounding** (Levin 1953; Khosravi et al. 2021). In the finite
strata model, let `P(z) > 0` with `∑_z P(z) = 1`, `0 < e(z) < 1` and `0 ≤ r₀(z), r₁(z) ≤ 1`,
let the risk among the unexposed be positive, and assume no confounding: the mean of `r₀` among
the exposed equals its mean among the unexposed,
`∑_z P(z) e(z) r₀(z) / Pe = ∑_z P(z) (1 - e(z)) r₀(z) / (1 - Pe)`. Then Levin's formula with
`Pe` and the crude risk ratio equals the causal attributable fraction.

Source: Khosravi et al. (2021), on Levin's formula "assuming no confounding". -/
@[nolint unusedArguments]
public theorem levin_crudeRR_eq_causalPAF (pz e r₀ r₁ : 𝒵 → ℝ) (hpz : ∀ z, 0 < pz z)
    (hsum : ∑ z, pz z = 1) (he0 : ∀ z, 0 < e z) (he1 : ∀ z, e z < 1) (hr₀ : ∀ z, 0 ≤ r₀ z)
    (hr₀' : ∀ z, r₀ z ≤ 1) (hr₁ : ∀ z, 0 ≤ r₁ z) (hr₁' : ∀ z, r₁ z ≤ 1)
    (hunexp : 0 < riskUnexposed pz e r₀)
    (hnoconf : (∑ z, pz z * e z * r₀ z) / exposurePrevalence pz e = riskUnexposed pz e r₀) :
    levin (exposurePrevalence pz e) (crudeRR pz e r₀ r₁) = causalPAF pz e r₀ r₁ := by
  refine levin_crudeRR_eq_causalPAF_of_ne_zero pz e r₀ r₁ hunexp.ne' ?_ hnoconf
  have hA : 0 ≤ ∑ z, pz z * e z * r₁ z :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (mul_nonneg (hpz z).le (he0 z).le) (hr₁ z)
  have hB : 0 ≤ ∑ z, pz z * (1 - e z) * r₀ z :=
    Finset.sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (hpz z).le (sub_nonneg.mpr (he1 z).le)) (hr₀ z)
  have hB' : (∑ z, pz z * (1 - e z) * r₀ z) ≠ 0 := by
    intro h
    have := hunexp.ne'
    rw [riskUnexposed, h, zero_div] at this
    exact this rfl
  have hO : observedRisk pz e r₀ r₁ =
      (∑ z, pz z * e z * r₁ z) + ∑ z, pz z * (1 - e z) * r₀ z := by
    simp only [observedRisk, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  rw [hO]
  exact (add_pos_of_nonneg_of_pos hA (lt_of_le_of_ne hB (Ne.symm hB'))).ne'

end WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
