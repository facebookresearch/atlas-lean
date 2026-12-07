/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPIdpReflexiveFloorCharacterization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests of the reflexive floor criterion

The weights `(1, 1, 3)` satisfy the criterion with a nontrivial height-two witness.
The reflexive weights `(1, 3, 10, 15)` fail the criterion at the weight `10` and parameter `7`.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 4.
-/

namespace MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPIdpReflexiveFloorCharacterization

open MetaMathlibExt

private theorem positive_reflexive : IsReflexive (weightedSimplex ![1, 1, 3]) := by
  exact (reflexive_iff_weight_dvd ![1, 1, 3] (by decide)).2 (by decide)

private theorem positive_idp : HasIDP (weightedSimplex ![1, 1, 3]) := by
  apply (idp_reflexive_floor_characterization ![1, 1, 3] (by decide) positive_reflexive).2
  intro j b hb hblt hheight
  fin_cases j
  · change b < 1 at hblt
    omega
  · change b < 1 at hblt
    omega
  · change b < 3 at hblt
    interval_cases b
    · exact False.elim (of_decide_eq_false rfl hheight)
    · refine ⟨1, ?_⟩
      decide

private theorem negative_reflexive : IsReflexive (weightedSimplex ![1, 3, 10, 15]) := by
  exact (reflexive_iff_weight_dvd ![1, 3, 10, 15] (by decide)).2 (by decide)

private theorem negative_not_idp : ¬HasIDP (weightedSimplex ![1, 3, 10, 15]) := by
  intro hidp
  obtain ⟨c, hcpos, hclt, hcompat, hheight⟩ :=
    (idp_reflexive_floor_characterization ![1, 3, 10, 15] (by decide) negative_reflexive).1
      hidp (2 : Fin 4) 7 (by decide) (by decide) (by decide)
  have hcarry := hcompat 1 (by decide)
  interval_cases c <;> revert hheight hcarry <;> decide

end MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPIdpReflexiveFloorCharacterization
