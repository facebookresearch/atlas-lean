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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Levin's formula without confounding

In the finite strata model with positive normalized weights, exposure probabilities strictly
between zero and one, stratum-specific risks in $[0, 1]$, and a positive risk among the
unexposed, Levin's formula with the population exposure prevalence and the crude risk ratio
equals the causal population attributable fraction when there is no confounding: the mean of
the unexposed risk among the exposed equals its mean among the unexposed. The proof rewrites
the counterfactual risk as the risk among the unexposed and the observed risk as a mixture of
the risks among the exposed and unexposed, then closes the resulting field identity.

## References

* Ahmad Khosravi, Maryam Nazemipour, Tomohiro Shinozaki, and Mohammad Ali Mansournia,
  *Population attributable fraction in textbooks: Time to revise*, Global Epidemiology 3 (2021),
  article 100062, on Levin's formula "assuming no confounding".
  https://pmc.ncbi.nlm.nih.gov/articles/PMC10445975/
* M. L. Levin, *The occurrence of lung cancer in man*, Acta Unio Internationalis Contra Cancrum
  9(3) (1953), pp. 531–541, the original source of Levin's formula.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinCrudeRREqCausalPAF

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
  (causalPAF exposurePrevalence levin observedRisk)

variable {𝒵 : Type*} [Fintype 𝒵]

/-- For real `Pe`, `Re` and `Ru ≠ 0` with `Pe * Re + (1 - Pe) * Ru ≠ 0`, Levin's formula at `Pe`
and the ratio `Re / Ru` equals `1 - Ru / (Pe * Re + (1 - Pe) * Ru)`. -/
private theorem levin_eq_one_sub {Pe Re Ru : ℝ} (hRu : Ru ≠ 0)
    (hX : Pe * Re + (1 - Pe) * Ru ≠ 0) :
    Pe * (Re / Ru - 1) / (1 + Pe * (Re / Ru - 1)) = 1 - Ru / (Pe * Re + (1 - Pe) * Ru) := by
  have hNum : Pe * (Re / Ru - 1) = Pe * (Re - Ru) / Ru := by
    field_simp [hRu]
  have hDen : 1 + Pe * (Re / Ru - 1) = (Pe * Re + (1 - Pe) * Ru) / Ru := by
    field_simp [hRu]
    ring
  have hcancel : (Pe * (Re - Ru) / Ru) / ((Pe * Re + (1 - Pe) * Ru) / Ru) =
      Pe * (Re - Ru) / (Pe * Re + (1 - Pe) * Ru) := by
    rw [div_eq_div_iff (div_ne_zero hX hRu) hX]
    field_simp [hRu]
  rw [hDen, hNum, hcancel, div_eq_iff hX, sub_mul, div_mul_cancel₀ _ hX, one_mul]
  ring

/-- **Levin's formula without confounding** (Levin 1953; Khosravi et al. 2021). In the finite
strata model, let `P(z) > 0` with `∑_z P(z) = 1`, `0 < e(z) < 1` and `0 ≤ r₀(z), r₁(z) ≤ 1`,
let the risk among the unexposed be positive, and assume no confounding: the mean of `r₀` among
the exposed equals its mean among the unexposed,
`∑_z P(z) e(z) r₀(z) / Pe = ∑_z P(z) (1 - e(z)) r₀(z) / (1 - Pe)`. Then Levin's formula with
`Pe` and the crude risk ratio equals the causal attributable fraction.

Source: Khosravi et al. (2021), on Levin's formula "assuming no confounding". -/
theorem levin_crudeRR_eq_causalPAF (pz e r₀ r₁ : 𝒵 → ℝ) (hpz : ∀ z, 0 < pz z)
    (hsum : ∑ z, pz z = 1) (he0 : ∀ z, 0 < e z) (he1 : ∀ z, e z < 1) (hr₀ : ∀ z, 0 ≤ r₀ z)
    (hr₀' : ∀ z, r₀ z ≤ 1) (hr₁ : ∀ z, 0 ≤ r₁ z) (hr₁' : ∀ z, r₁ z ≤ 1)
    (hunexp : 0 < riskUnexposed pz e r₀)
    (hnoconf : (∑ z, pz z * e z * r₀ z) / exposurePrevalence pz e = riskUnexposed pz e r₀) :
    levin (exposurePrevalence pz e) (crudeRR pz e r₀ r₁) = causalPAF pz e r₀ r₁ := by
  have _ := hr₀
  have _ := hr₀'
  have _ := hr₁'
  have hstrata : (Finset.univ : Finset 𝒵).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hPe : 0 < exposurePrevalence pz e :=
    Finset.sum_pos (fun z _ ↦ mul_pos (hpz z) (he0 z)) hstrata
  have hPe' : 0 < 1 - exposurePrevalence pz e := by
    calc
      0 < ∑ z, pz z * (1 - e z) :=
        Finset.sum_pos (fun z _ ↦ mul_pos (hpz z) (sub_pos.mpr (he1 z))) hstrata
      _ = 1 - exposurePrevalence pz e := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, exposurePrevalence]
  have hE0 : (∑ z, pz z * e z * r₀ z) =
      exposurePrevalence pz e * riskUnexposed pz e r₀ := by
    have h := (div_eq_iff hPe.ne').mp hnoconf
    calc (∑ z, pz z * e z * r₀ z) = riskUnexposed pz e r₀ * exposurePrevalence pz e := h
      _ = exposurePrevalence pz e * riskUnexposed pz e r₀ := by ring
  have hU : (∑ z, pz z * (1 - e z) * r₀ z) =
      (1 - exposurePrevalence pz e) * riskUnexposed pz e r₀ := by
    rw [riskUnexposed, mul_div_cancel₀ _ hPe'.ne']
  have hA : (∑ z, pz z * e z * r₁ z) = exposurePrevalence pz e * riskExposed pz e r₁ := by
    rw [riskExposed, mul_div_cancel₀ _ hPe.ne']
  have hB0 : (∑ z, pz z * r₀ z) = riskUnexposed pz e r₀ := by
    have hsplit : (∑ z, pz z * r₀ z) =
        (∑ z, pz z * e z * r₀ z) + ∑ z, pz z * (1 - e z) * r₀ z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [hsplit, hE0, hU]
    ring
  have hObs : observedRisk pz e r₀ r₁ = exposurePrevalence pz e * riskExposed pz e r₁ +
      (1 - exposurePrevalence pz e) * riskUnexposed pz e r₀ := by
    simp only [observedRisk, mul_add, ← mul_assoc, Finset.sum_add_distrib, hA, hU]
  have hUpos : 0 < (∑ z, pz z * (1 - e z) * r₀ z) := by
    rw [hU]
    exact mul_pos hPe' hunexp
  have hApos : 0 ≤ (∑ z, pz z * e z * r₁ z) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hpz z).le (he0 z).le) (hr₁ z)
  have hTotal : 0 < exposurePrevalence pz e * riskExposed pz e r₁ +
      (1 - exposurePrevalence pz e) * riskUnexposed pz e r₀ := by
    rw [← hA, ← hU]
    exact add_pos_of_nonneg_of_pos hApos hUpos
  unfold levin causalPAF crudeRR
  rw [hB0, hObs]
  exact levin_eq_one_sub hunexp.ne' hTotal.ne'

end Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinCrudeRREqCausalPAF
