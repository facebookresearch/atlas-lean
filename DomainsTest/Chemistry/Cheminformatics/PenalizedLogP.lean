/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Cheminformatics.PenalizedLogP
import Mathlib.Tactic.NormNum.Ineq

/-!
# Regression checks for penalized logP

The ring examples supply sizes, not molecular graphs; `{6}` represents the perceived ring of
benzene. All scores used in molecular comparisons have accessibility in `[1, 10]`. The final
checks deliberately evaluate the total real formula outside that interval.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.PenalizedLogP

-- The boundary is strict, repeated sizes count separately, and eight is not penalized twice.
private theorem benzene_ring : ringPenalty {6} = 0 := by decide
private theorem repeated_seven : ringPenalty {7, 7} = 2 := by decide
private theorem single_eight : ringPenalty {8} = 1 := by decide
private theorem mixed_ring_sizes : ringPenalty {5, 6, 7, 8} = 2 := by decide

-- At fixed logP and accessibility, one additional ring larger than six reduces the score by one.
private theorem scores_from_rings :
    penalizedLogPFromRings 5 2 {7, 7} = 1 ∧ penalizedLogPFromRings 5 2 {8} = 2 := by
  simp only [penalizedLogPFromRings, ringPenalty_two_sevens, ringPenalty_one_eight]
  norm_num [penalizedLogP]

-- A gain of three offsets one unit of extra synthetic difficulty and two extra large rings.
private theorem tied_scores : penalizedLogP 4 2 0 = penalizedLogP 7 3 2 := by
  norm_num [penalizedLogP]

private theorem insufficient_gain : penalizedLogP 6 3 2 < penalizedLogP 4 2 0 := by
  norm_num [penalizedLogP]

-- The whole admissible interval at logP = 5 and r = 2, including its sharp endpoints.
private theorem admissible_scores (saScore : ℝ) (h : saScore ∈ Set.Icc 1 10) :
    penalizedLogP 5 saScore 2 ∈ Set.Icc (-7) 2 := by
  constructor
  · convert penalizedLogP_lower_bound 5 saScore 2 h using 1
    norm_num
  · convert (penalizedLogP_upper_bounds 5 saScore 2 h).1 using 1
    norm_num

private theorem endpoint_scores : penalizedLogP 5 1 2 = 2 ∧ penalizedLogP 5 10 2 = -7 := by
  norm_num [penalizedLogP]

-- Dropping one endpoint hypothesis can break its bound, even with the same ring count.
private theorem inadmissible_scores : 2 < penalizedLogP 5 0 2 ∧ penalizedLogP 5 11 2 < -7 := by
  norm_num [penalizedLogP]

end Domains.Chemistry.Cheminformatics.PenalizedLogP
