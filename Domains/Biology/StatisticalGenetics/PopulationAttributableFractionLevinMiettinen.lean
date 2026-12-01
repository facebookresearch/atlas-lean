/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Levin and Miettinen formulas for the crude risk ratio

For $0 < P_e < 1$ and $RR > 0$, substituting $P_c = P_e RR / (P_e RR + 1 - P_e)$ into
Miettinen's formula gives Levin's formula. The substitution is justified for the crude risk ratio
in a finite strata model with positive normalized weights, exposure probabilities strictly between
zero and one, stratum-specific risks in $[0, 1]$, and positive risks among the exposed and
unexposed. This algebraic agreement does not assert that the crude formulas estimate a causal
quantity under confounding.

## References

* Ahmad Khosravi, Maryam Nazemipour, Tomohiro Shinozaki, and Mohammad Ali Mansournia,
  *Population attributable fraction in textbooks: Time to revise*, Global Epidemiology 3 (2021),
  article 100062, “Calculation”, equations (3)–(5).
  https://pmc.ncbi.nlm.nih.gov/articles/PMC10445975/
* M. L. Levin, *The occurrence of lung cancer in man*, Acta Unio Internationalis Contra Cancrum
  9(3) (1953), pp. 531–541, the original source of Levin's formula.
* O. S. Miettinen, *Proportion of disease caused or prevented by a given exposure, trait or
  intervention*, American Journal of Epidemiology 99(5) (1974), pp. 325–332, the original source of
  Miettinen's formula.
* Tessa Strain, Søren Brage, Stephen J Sharp, Justin Richards, Marko Tainio, Ding Ding,
  Jacques Benichou, and Paul Kelly, *Use of the prevented fraction for the population to determine
  deaths averted by existing prevalence of physical activity: a descriptive study*,
  The Lancet Global Health 8(7) (2020), pp. e920–e930, cited by Khosravi et al. for equation (5).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted (exposurePrevalence levin observedRisk)

variable {𝒵 : Type*} [Fintype 𝒵]

/-- Miettinen's formula `Pc (RR - 1) / RR`. It is meaningful for `RR ≠ 0`; at `RR = 0`, Lean's
convention `x / 0 = 0` makes the value `0`. -/
noncomputable def miettinen (Pc RR : ℝ) : ℝ :=
  Pc * (RR - 1) / RR

/-- The risk among the exposed, `P(Y = 1 | E = 1) = ∑_z P(z) e(z) r₁(z) / Pe`. It is meaningful when
`Pe > 0`; if `Pe = 0`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def riskExposed (pz e r₁ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * e z * r₁ z) / exposurePrevalence pz e

/-- The risk among the unexposed, `P(Y = 1 | E = 0) = ∑_z P(z) (1 - e(z)) r₀(z) / (1 - Pe)`. It is
meaningful when `Pe < 1`; if `Pe = 1`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def riskUnexposed (pz e r₀ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * (1 - e z) * r₀ z) / (1 - exposurePrevalence pz e)

/-- The crude risk ratio `P(Y = 1 | E = 1) / P(Y = 1 | E = 0)`. It is meaningful when `0 < Pe < 1`
and the risk among the unexposed is positive; a zero denominator gives `0` by Lean's convention
`x / 0 = 0`. -/
noncomputable def crudeRR (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  riskExposed pz e r₁ / riskUnexposed pz e r₀

/-- The exposure prevalence among cases, `Pc = P(E = 1 | Y = 1) = ∑_z P(z) e(z) r₁(z) / P(Y = 1)`.
It is meaningful when `P(Y = 1) > 0`; if `P(Y = 1) = 0`, Lean's convention `x / 0 = 0` makes the
value `0`. -/
noncomputable def casePrevalence (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * e z * r₁ z) / observedRisk pz e r₀ r₁

/-- **Levin equals Miettinen for the crude risk ratio** (Miettinen 1974; Khosravi et al. 2021,
(4)–(5)). For real `Pe ∈ (0, 1)` and `RR > 0`, with `Pc = Pe RR / (Pe RR + 1 - Pe)`, Levin's
formula `levin Pe RR` equals Miettinen's formula `miettinen Pc RR`. In the finite strata model
with `P(z) > 0`, `∑_z P(z) = 1`, `0 < e(z) < 1`, `0 ≤ r₀(z), r₁(z) ≤ 1` and positive risks among
the exposed and among the unexposed, the exposure prevalence among cases satisfies
`Pc = Pe RR_c / (Pe RR_c + 1 - Pe)` for the crude risk ratio `RR_c`.

Source: Khosravi et al. (2021), (4) and (5). -/
theorem levin_eq_miettinen :
    (∀ Pe RR : ℝ, 0 < Pe → Pe < 1 → 0 < RR →
      levin Pe RR = miettinen (Pe * RR / (Pe * RR + 1 - Pe)) RR) ∧
    ∀ pz e r₀ r₁ : 𝒵 → ℝ, (∀ z, 0 < pz z) → ∑ z, pz z = 1 → (∀ z, 0 < e z) → (∀ z, e z < 1) →
      (∀ z, 0 ≤ r₀ z) → (∀ z, r₀ z ≤ 1) → (∀ z, 0 ≤ r₁ z) → (∀ z, r₁ z ≤ 1) →
      0 < riskExposed pz e r₁ → 0 < riskUnexposed pz e r₀ →
      casePrevalence pz e r₀ r₁ =
        exposurePrevalence pz e * crudeRR pz e r₀ r₁ /
          (exposurePrevalence pz e * crudeRR pz e r₀ r₁ + 1 - exposurePrevalence pz e) := by
  constructor
  · intro Pe RR hPe₀ hPe₁ hRR
    have hden : 0 < Pe * RR + (1 - Pe) := add_pos (mul_pos hPe₀ hRR) (sub_pos.mpr hPe₁)
    unfold levin miettinen
    rw [show 1 + Pe * (RR - 1) = Pe * RR + (1 - Pe) by ring, add_sub_assoc]
    field_simp [hden.ne', hRR.ne']
  · intro pz e r₀ r₁ hpz hsum he0 he1 _ _ _ _ hexp hunexp
    have hstrata : (Finset.univ : Finset 𝒵).Nonempty := by
      by_contra! hempty
      rw [hempty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    have hPe : 0 < exposurePrevalence pz e :=
      Finset.sum_pos (fun z _ ↦ mul_pos (hpz z) (he0 z)) hstrata
    have hPe' : 0 < 1 - exposurePrevalence pz e := by
      calc
        0 < ∑ z, pz z * (1 - e z) :=
          Finset.sum_pos (fun z _ ↦ mul_pos (hpz z) (sub_pos.mpr (he1 z))) hstrata
        _ = 1 - exposurePrevalence pz e := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, exposurePrevalence]
    have hA : (∑ z, pz z * e z * r₁ z) = exposurePrevalence pz e * riskExposed pz e r₁ := by
      rw [riskExposed, mul_div_cancel₀ _ hPe.ne']
    have hU : (∑ z, pz z * (1 - e z) * r₀ z) =
        (1 - exposurePrevalence pz e) * riskUnexposed pz e r₀ := by
      rw [riskUnexposed, mul_div_cancel₀ _ hPe'.ne']
    have hObserved : observedRisk pz e r₀ r₁ = exposurePrevalence pz e * riskExposed pz e r₁ +
        (1 - exposurePrevalence pz e) * riskUnexposed pz e r₀ := by
      simp only [observedRisk, mul_add, ← mul_assoc, Finset.sum_add_distrib, hA, hU]
    have hTotal : 0 < exposurePrevalence pz e * riskExposed pz e r₁ +
        (1 - exposurePrevalence pz e) * riskUnexposed pz e r₀ :=
      add_pos (mul_pos hPe hexp) (mul_pos hPe' hunexp)
    have hden : 0 < exposurePrevalence pz e * (riskExposed pz e r₁ / riskUnexposed pz e r₀) +
        (1 - exposurePrevalence pz e) :=
      add_pos (mul_pos hPe (div_pos hexp hunexp)) hPe'
    rw [casePrevalence, crudeRR, hA, hObserved, add_sub_assoc]
    field_simp [hTotal.ne', hden.ne', hunexp.ne']

end Domains.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
