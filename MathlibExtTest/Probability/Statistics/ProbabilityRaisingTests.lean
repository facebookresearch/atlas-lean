/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.ProbabilityRaising
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite populations for probability raising

Let `H`, `U` and `V` be the three coordinates of a uniform point in `Fin 2 × Fin 4 × Fin 4`.
At `H = 0`, `A` uses the first two values of `U` and `B` the first value of `V`. At `H = 1`,
the thresholds rise to three and two. Thus the events can be associated marginally even when
they are independent within each stratum. The second example uses nested events from this
same probability space to test the finite-ratio domain.
-/

open MeasureTheory ProbabilityTheory ProbabilityRaising Set

namespace ProbabilityRaisingTests

private abbrev Ω := Fin 2 × Fin 4 × Fin 4
private noncomputable abbrev P : Measure Ω := uniformOn univ
private abbrev H : Finset Ω := Finset.univ.filter fun w => w.1 = 1
private abbrev A : Finset Ω := Finset.univ.filter fun w => w.2.1.val < 2 + w.1.val
private abbrev B : Finset Ω := Finset.univ.filter fun w => w.2.2.val < 1 + w.1.val

private theorem prob_eq_card (s : Finset Ω) : P.real (s : Set Ω) = (s.card : ℝ) / 32 := by
  rw [Measure.real, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
  norm_num [Ω, Fintype.card_prod]

private theorem cond_eq_card (s t : Finset Ω) :
    (P[|(s : Set Ω)]).real (t : Set Ω) = ((s ∩ t).card : ℝ) / s.card := by
  simp only [Measure.real, cond_apply s.measurableSet, ← Finset.coe_inter, uniformOn_univ,
    Measure.count_apply_finset, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div,
    ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_fin, Ω]
  ring

private theorem latent_marginals :
    P.real (H : Set Ω) = 1 / 2 ∧ P.real (A : Set Ω) = 5 / 8 ∧ P.real (B : Set Ω) = 3 / 8 ∧
      P.real ((A : Set Ω) ∩ B) = 1 / 4 := by
  simp only [← Finset.coe_inter, prob_eq_card]
  norm_num [show H.card = 16 by decide, show A.card = 20 by decide,
    show B.card = 12 by decide, show (A ∩ B).card = 8 by decide]

private theorem stratumValues (s : Finset Ω) (ds a b j : ℕ) (hs : s.card = ds)
    (ha : (s ∩ A).card = a) (hb : (s ∩ B).card = b) (hj : (s ∩ (A ∩ B)).card = j) :
    (P[|(s : Set Ω)]).real A = a / (ds : ℝ) ∧ (P[|(s : Set Ω)]).real B = b / (ds : ℝ) ∧
      (P[|(s : Set Ω)]).real ((A : Set Ω) ∩ B) = j / (ds : ℝ) := by
  simp only [← Finset.coe_inter, cond_eq_card, hs, ha, hb, hj, and_self]

private theorem indep_of_product (s : Finset Ω)
    (h : (P[|(s : Set Ω)]).real ((A : Set Ω) ∩ B) =
      (P[|(s : Set Ω)]).real A * (P[|(s : Set Ω)]).real B) :
    IndepSet (A : Set Ω) B (P[|(s : Set Ω)]) := by
  apply (indepSet_iff_measure_inter_eq_mul A.measurableSet B.measurableSet _).2
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
  simpa only [Measure.real, ENNReal.toReal_mul] using h

private theorem screened_low :
    (P[|((H : Set Ω)ᶜ)]).real A = 1 / 2 ∧ (P[|((H : Set Ω)ᶜ)]).real B = 1 / 4 ∧
      IndepSet (A : Set Ω) B (P[|((H : Set Ω)ᶜ)]) := by
  rw [← Finset.coe_compl]
  obtain ⟨ha, hb, hj⟩ := stratumValues Hᶜ 16 8 4 2 (by decide) (by decide) (by decide) (by decide)
  refine ⟨by rw [ha]; norm_num, by rw [hb]; norm_num, indep_of_product Hᶜ ?_⟩
  rw [ha, hb, hj]
  norm_num

private theorem screened_high :
    (P[|(H : Set Ω)]).real A = 3 / 4 ∧ (P[|(H : Set Ω)]).real B = 1 / 2 ∧
      IndepSet (A : Set Ω) B (P[|(H : Set Ω)]) := by
  obtain ⟨ha, hb, hj⟩ := stratumValues H 16 12 8 6 (by decide) (by decide) (by decide) (by decide)
  refine ⟨by rw [ha]; norm_num, by rw [hb]; norm_num, indep_of_product H ?_⟩
  rw [ha, hb, hj]
  norm_num

private theorem pooled_ratios :
    raisingRatio P A B = 6 / 5 ∧ raisingRatio P B A = 10 / 9 := by
  simp only [raisingRatio, ← Finset.coe_compl, cond_eq_card]
  norm_num only [and_self, show (A ∩ B).card = 8 by decide, show (B ∩ A).card = 8 by decide,
    show (Aᶜ ∩ B).card = 4 by decide, show (Bᶜ ∩ A).card = 12 by decide,
    show A.card = 20 by decide, show B.card = 12 by decide,
    show Aᶜ.card = 12 by decide, show Bᶜ.card = 20 by decide]

private abbrev C : Finset Ω := Finset.univ.filter fun w => w.2.1.val < 2
private abbrev D : Finset Ω := Finset.univ.filter fun w => w.2.1.val < 1

-- D lies strictly inside C. The article's disjunction holds, but one denominator vanishes.
private theorem nested :
    (D : Set Ω) ⊆ C ∧ P.real C = 1 / 2 ∧ P.real D = 1 / 4 ∧
      P.real ((C : Set Ω) ∩ D) = 1 / 4 ∧ (P[|(C : Set Ω)]).real D < 1 ∧
      (P[|(C : Set Ω)ᶜ]).real D = 0 ∧ (P[|(C : Set Ω)ᶜ]).real D < (P[|(C : Set Ω)]).real D := by
  refine ⟨Finset.coe_subset.mpr (show D ⊆ C by decide), ?_⟩
  simp only [← Finset.coe_inter, ← Finset.coe_compl, prob_eq_card, cond_eq_card]
  norm_num only [and_self, show C.card = 16 by decide, show D.card = 8 by decide,
    show (C ∩ D).card = 8 by decide, show (Cᶜ ∩ D).card = 0 by decide,
    show Cᶜ.card = 16 by decide]

-- Distinct coordinate thresholds: the common marginal is one half and neither event raises
-- the other. Taking the complement of C instead gives strict negative association.
example : (P[|(C : Set Ω)]).real H = (P[|(C : Set Ω)ᶜ]).real H ∧
    raisingRatio P C H = 1 ∧ raisingRatio P H C = 1 ∧
    (P[|(C : Set Ω)]).real (C : Set Ω)ᶜ < (P[|(C : Set Ω)ᶜ]).real (C : Set Ω)ᶜ := by
  simp only [raisingRatio, ← Finset.coe_compl, cond_eq_card]
  norm_num only [and_self, show (C ∩ H).card = 8 by decide, show (Cᶜ ∩ H).card = 8 by decide,
    show (H ∩ C).card = 8 by decide, show (Hᶜ ∩ C).card = 8 by decide,
    show (C ∩ Cᶜ).card = 0 by decide, show (Cᶜ ∩ Cᶜ).card = 16 by decide,
    show C.card = 16 by decide, show H.card = 16 by decide,
    show Cᶜ.card = 16 by decide, show Hᶜ.card = 16 by decide]

-- Both comparisons can be evaluated on the pooled population and agree with the two strict
-- inequalities. In particular, conditioning on H (not conditioning on A or B) screens them off.
example : (P[|(A : Set Ω)ᶜ]).real B < (P[|(A : Set Ω)]).real B ∧
    (P[|(B : Set Ω)ᶜ]).real A < (P[|(B : Set Ω)]).real A ∧
    raisingRatio P B A < raisingRatio P A B := by
  obtain ⟨_, ha, hb, hj⟩ := latent_marginals
  have h := (condReal_compl_lt_iff (B := (B : Set Ω)) A.measurableSet (by rw [ha]; norm_num)
    (by rw [ha]; norm_num)).2 (by rw [ha, hb, hj]; norm_num)
  refine ⟨h, (condReal_compl_lt_iff_swap A.measurableSet B.measurableSet (by rw [ha]; norm_num)
    (by rw [ha]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num)).1 h, ?_⟩
  apply (ratio_swap_lt_iff A.measurableSet B.measurableSet (by rw [ha]; norm_num)
    (by rw [ha]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num)
    (by rw [hj, ha]; norm_num) (by rw [hj, hb]; norm_num) (by rw [ha, hb, hj]; norm_num)).2
  rw [hb, ha]
  norm_num

-- The one-direction difference theorem also applies to an impossible outcome B.
example : (P[|(A : Set Ω)]).real ∅ - (P[|(A : Set Ω)ᶜ]).real ∅ = 0 := by
  have ha := latent_marginals.2.1
  rw [condReal_sub_condReal_compl A.measurableSet (by rw [ha]; norm_num) (by rw [ha]; norm_num)]
  simp [Measure.real]

-- Dropping positive association can reverse the ratio comparison even with full support:
-- the low stratum has smaller marginal probability than A, but the larger forward ratio.
private theorem reversed_without_association :
    P.real (H : Set Ω)ᶜ < P.real (A : Set Ω) ∧
      raisingRatio P (H : Set Ω)ᶜ A = 2 / 3 ∧ raisingRatio P A (H : Set Ω)ᶜ = 3 / 5 := by
  simp only [raisingRatio, compl_compl, ← Finset.coe_compl, cond_eq_card, prob_eq_card]
  norm_num only [and_self, show (Hᶜ ∩ A).card = 8 by decide, show (H ∩ A).card = 12 by decide,
    show (A ∩ Hᶜ).card = 8 by decide, show (Aᶜ ∩ Hᶜ).card = 8 by decide,
    show Hᶜ.card = 16 by decide, show H.card = 16 by decide,
    show A.card = 20 by decide, show Aᶜ.card = 12 by decide]

end ProbabilityRaisingTests
