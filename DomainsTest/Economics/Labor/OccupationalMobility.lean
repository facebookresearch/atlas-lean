/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.OccupationalMobility

/-!
# Tests for the two-occupation economy with random education costs

The wages follow the case split of the source at its two corner skill ratios, the benefit of
education vanishes once the wages agree, and the next generation's competitive equilibrium skill
ratio exists, lies below `λ̄` under (A1) and is unique for cost laws without mass points; in
particular, under (A1) the skill ratio `λ̄` itself is never a competitive equilibrium skill ratio.

Source: D. Mookherjee and S. Napel, "Intergenerational mobility and macroeconomic history
dependence", *Journal of Economic Theory* 137(1):49–78, 2007, Section 2, wages (1) and (2),
Lemma 1 and footnote 10.
-/

namespace DomainsTest.Economics.Labor.OccupationalMobility

open Set MeasureTheory MathlibExt.Economics.OccupationalMobility

variable (E : TwoOccupationEconomy)

-- At the skill ratio `λ̲` the unskilled wage is the reservation wage.
example : E.wageUnskilled E.lamLow = E.reservationWage := by
  simp [TwoOccupationEconomy.wageUnskilled]

-- From `λ̄` on, both wages are the common marginal product at `λ̄`.
example {l : ℝ} (hl : E.lamBar ≤ l) : E.wageSkilled l = E.wageUnskilled l := by
  have h1 : ¬ l ≤ E.lamLow := fun h => (E.lamLow_mem.2.trans_le hl).not_ge h
  have h2 : ¬ l < E.lamBar := not_lt.mpr hl
  simp only [TwoOccupationEconomy.wageSkilled, TwoOccupationEconomy.wageUnskilled, h1, h2,
    ite_false]
  exact E.marginalUnskilled_lamBar.symm

-- Education brings no benefit once the wages agree.
example {l : ℝ} (hl : E.lamBar ≤ l) : E.benefit l = 0 := E.benefit_eq_zero_of_le hl

-- Every current skill ratio has a competitive equilibrium skill ratio in the next generation.
example {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : ∃ l', E.IsCompetitiveEquilibrium l l' :=
  (E.exists_isCompetitiveEquilibrium_and_lt_and_unique hl).1

-- Under (A1), the skill ratio `λ̄` is not a competitive equilibrium skill ratio.
example (hA1 : E.A1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ¬ E.IsCompetitiveEquilibrium l E.lamBar := fun h =>
  lt_irrefl _ ((E.exists_isCompetitiveEquilibrium_and_lt_and_unique hl).2.1 hA1 _ h)

-- Without mass points, the next generation's competitive equilibrium skill ratio is unique.
example [NullSingletonClass E.costLaw] {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ∃! l', E.IsCompetitiveEquilibrium l l' :=
  (E.exists_isCompetitiveEquilibrium_and_lt_and_unique hl).2.2 inferInstance

end DomainsTest.Economics.Labor.OccupationalMobility
