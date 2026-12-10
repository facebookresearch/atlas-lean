/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NumberNeededToVaccinate
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Regressions for the number needed to vaccinate with an added procedural risk -/

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.NumberNeededToVaccinate.Tests

open MeasureTheory ProbabilityTheory
open numberNeededToVaccinate (community procedureMortality)

/-! ### A worked example

A daily incidence `D = 1/1000`, a case fatality `C = 1/100`, a probability `I = 1/50` of
infection within `30` days of the procedure and an attributable mortality `R = 1/10`. Then
`S = 1/500`, `365 D C = 73/20000` and `S + 335 D C = 107/20000`. -/

example : procedureMortality (1 / 50) (1 / 10) = 1 / 500 := by
  norm_num [procedureMortality]

example : community (1 / 1000) (1 / 100) = 20000 / 73 := by
  norm_num [community]

example : numberNeededToVaccinate (1 / 1000) (1 / 100) (1 / 50) (1 / 10) = 20000 / 107 := by
  norm_num [numberNeededToVaccinate, procedureMortality]

-- The bound `NNV_surgical ≤ 1 / (335 D C) = 20000 / 67` holds, and it is strict here.
example : numberNeededToVaccinate (1 / 1000) (1 / 100) (1 / 50) (1 / 10) ≤
    1 / (335 * (1 / 1000) * (1 / 100)) :=
  numberNeededToVaccinate_le_one_div (by norm_num [procedureMortality]) (by norm_num) (by norm_num)

example : numberNeededToVaccinate (1 / 1000) (1 / 100) (1 / 50) (1 / 10) <
    1 / (335 * (1 / 1000) * (1 / 100)) := by
  norm_num [numberNeededToVaccinate, procedureMortality]

-- The ratio of the two numbers is `(20000 / 73) / (20000 / 107) = 107 / 73`.
example : community (1 / 1000) (1 / 100) /
    numberNeededToVaccinate (1 / 1000) (1 / 100) (1 / 50) (1 / 10) = 107 / 73 := by
  rw [community_div_numberNeededToVaccinate]
  norm_num [procedureMortality]

-- `S = 1/500 > 30 D C = 3/10000`, so the procedure lowers the number needed to vaccinate.
example : numberNeededToVaccinate (1 / 1000) (1 / 100) (1 / 50) (1 / 10) <
    community (1 / 1000) (1 / 100) :=
  (numberNeededToVaccinate_lt_community_iff (by norm_num [procedureMortality]) (by norm_num)
    (by norm_num)).2 (by norm_num [procedureMortality])

/-! ### Boundary cases -/

-- `S = 3/10000 = 30 D C`: the window replaces `30` days of community risk by the same risk, and
-- the two numbers agree.
example : numberNeededToVaccinate (1 / 1000) (1 / 100) (3 / 100) (1 / 100) =
    community (1 / 1000) (1 / 100) := by
  norm_num [numberNeededToVaccinate, procedureMortality, community]

example : ¬ numberNeededToVaccinate (1 / 1000) (1 / 100) (3 / 100) (1 / 100) <
    community (1 / 1000) (1 / 100) := by
  rw [numberNeededToVaccinate_lt_community_iff (by norm_num [procedureMortality]) (by norm_num)
    (by norm_num)]
  norm_num [procedureMortality]

-- With no incidence, `x / 0 = 0` makes the community number `0`, and the bound
-- `NNV_surgical ≤ 1 / (335 D C)` fails when `S > 0`: its positivity hypotheses are needed.
example (C : ℝ) : community 0 C = 0 := by
  simp [community]

example : numberNeededToVaccinate 0 1 1 1 = 1 := by
  norm_num [numberNeededToVaccinate, procedureMortality]

example : ¬ numberNeededToVaccinate 0 1 1 1 ≤ 1 / (335 * 0 * 1) := by
  norm_num [numberNeededToVaccinate, procedureMortality]

-- With `S = 0` the ratio is the constant `335 / 365`: the ratio falls strictly with the incidence
-- only when `S > 0`.
example (x C R : ℝ) (hx : x ≠ 0) (hC : C ≠ 0) :
    community x C / numberNeededToVaccinate x C 0 R = 335 / 365 := by
  rw [community_div_numberNeededToVaccinate]
  simp only [procedureMortality, zero_mul, zero_add]
  field_simp

/-! ### Monotonicity

Doubling the incidence to `D = 2/1000` lowers both numbers and their ratio, and so does doubling
the case fatality to `C = 2/100`. -/

example : community (2 / 1000) (1 / 100) < community (1 / 1000) (1 / 100) :=
  strictAntiOn_community_numberNeededToVaccinate.1 (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)

example : numberNeededToVaccinate (2 / 1000) (1 / 100) (1 / 50) (1 / 10) <
    numberNeededToVaccinate (1 / 1000) (1 / 100) (1 / 50) (1 / 10) :=
  strictAntiOn_community_numberNeededToVaccinate.2.1 (by norm_num [procedureMortality])
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) (by norm_num) (by norm_num)

example : community (1 / 1000) (2 / 100) < community (1 / 1000) (1 / 100) :=
  strictAntiOn_community_numberNeededToVaccinate.2.2.1 (by norm_num : (0 : ℝ) < 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num)

example : numberNeededToVaccinate (1 / 1000) (2 / 100) (1 / 50) (1 / 10) <
    numberNeededToVaccinate (1 / 1000) (1 / 100) (1 / 50) (1 / 10) :=
  strictAntiOn_community_numberNeededToVaccinate.2.2.2 (by norm_num [procedureMortality])
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) (by norm_num) (by norm_num)

example : community (2 / 1000) (1 / 100) /
      numberNeededToVaccinate (2 / 1000) (1 / 100) (1 / 50) (1 / 10) <
    community (1 / 1000) (1 / 100) /
      numberNeededToVaccinate (1 / 1000) (1 / 100) (1 / 50) (1 / 10) :=
  strictAntiOn_community_div_numberNeededToVaccinate (by norm_num [procedureMortality])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### The expected number of fatal infections

The hypotheses of `integral_sum_indicator_inter_eq_mul` are satisfiable with `0 < D, C < 1`: under
the uniform probability on four outcomes, the infection `{0, 1}` has probability `D = 1/2`, and
the event `{0, 2}` has conditional probability `C = 1/2` given it. -/

private theorem uniformOn_real (t : Finset (Fin 4)) :
    (uniformOn Set.univ : Measure (Fin 4)).real (t : Set (Fin 4)) = t.card / 4 := by
  rw [measureReal_def, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter,
    ENNReal.toReal_div]
  simp

private theorem infected_real :
    (uniformOn Set.univ : Measure (Fin 4)).real (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) =
      1 / 2 := by
  rw [uniformOn_real]
  norm_num

private theorem cond_uniformOn_real (s t : Finset (Fin 4)) :
    (uniformOn Set.univ : Measure (Fin 4))[|(s : Set (Fin 4))].real (t : Set (Fin 4)) =
      (s.card / 4 : ℝ)⁻¹ * ((s ∩ t).card / 4) := by
  rw [measureReal_def, cond_apply (Finset.measurableSet _), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← Finset.coe_inter,
    uniformOn_real, uniformOn_real]

private theorem fatal_cond_real :
    (uniformOn Set.univ : Measure (Fin 4))[|(({0, 1} : Finset (Fin 4)) : Set (Fin 4))].real
      (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) = 1 / 2 := by
  rw [cond_uniformOn_real]
  norm_num [show ({0, 1} ∩ {0, 2} : Finset (Fin 4)) = {0} by decide]

-- On each of the `365` days of a year, so `𝔼[number of fatal infections] = 365 / 4`.
example : ∫ ω, ∑ _i : Fin 365, ((({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∩
      (({0, 2} : Finset (Fin 4)) : Set (Fin 4))).indicator (1 : Fin 4 → ℝ) ω
      ∂(uniformOn Set.univ : Measure (Fin 4)) = 365 / 4 := by
  rw [integral_sum_indicator_inter_eq_mul (fun _ ↦ Finset.measurableSet _)
    (fun _ ↦ Finset.measurableSet _) (fun _ ↦ infected_real) (fun _ ↦ fatal_cond_real)]
  norm_num

/-! ### The procedure-attributable mortality

The hypotheses of `procedureMortality_eq_measureReal_sub` are satisfiable: under the uniform
probability on four outcomes, the infection `{0, 1}` has probability `I = 1/2`, and the death
`{0, 1, 2}` has probability `1` given the infection and `1/2` without it, so that the crude
difference in mortality is `R = 1/2`. Then `S = I R = 1/4 = P(death) - P(death | not infected)`,
with `P(death) = 3/4`. -/

private theorem death_cond_infected :
    (uniformOn Set.univ : Measure (Fin 4))[|(({0, 1} : Finset (Fin 4)) : Set (Fin 4))].real
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 1 := by
  rw [cond_uniformOn_real]
  norm_num [show ({0, 1} ∩ {0, 1, 2} : Finset (Fin 4)) = {0, 1} by decide]

private theorem death_cond_uninfected :
    (uniformOn Set.univ : Measure (Fin 4))[|(({0, 1} : Finset (Fin 4)) : Set (Fin 4))ᶜ].real
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 1 / 2 := by
  rw [← Finset.coe_compl, cond_uniformOn_real]
  norm_num [show ({0, 1}ᶜ ∩ {0, 1, 2} : Finset (Fin 4)) = {2} by decide,
    show ({0, 1}ᶜ : Finset (Fin 4)) = {2, 3} by decide]

private theorem crude_difference :
    (uniformOn Set.univ : Measure (Fin 4))[|(({0, 1} : Finset (Fin 4)) : Set (Fin 4))].real
        (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) -
      (uniformOn Set.univ : Measure (Fin 4))[|(({0, 1} : Finset (Fin 4)) : Set (Fin 4))ᶜ].real
        (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 1 / 2 := by
  rw [death_cond_infected, death_cond_uninfected]
  norm_num

example : (uniformOn Set.univ : Measure (Fin 4)).real
    (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 3 / 4 := by
  rw [uniformOn_real]
  norm_num

-- `P(death) - P(death | not infected) = I R = 1/4`.
example : (uniformOn Set.univ : Measure (Fin 4)).real
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) -
    (uniformOn Set.univ : Measure (Fin 4))[|(({0, 1} : Finset (Fin 4)) : Set (Fin 4))ᶜ].real
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 1 / 4 := by
  rw [← (procedureMortality_eq_measureReal_sub (Finset.measurableSet _) infected_real
    crude_difference).1]
  norm_num [procedureMortality]

-- So `NNV_surgical = 1 / (1/4 + 335 D C)` for all `D` and `C`.
example (D C : ℝ) : numberNeededToVaccinate D C (1 / 2) (1 / 2) = 1 / (1 / 4 + 335 * D * C) := by
  rw [(procedureMortality_eq_measureReal_sub (Finset.measurableSet _) infected_real
    crude_difference).2 D C, uniformOn_real, death_cond_uninfected]
  norm_num

end Domains.Biology.Epidemiology.NumberNeededToVaccinate.Tests
