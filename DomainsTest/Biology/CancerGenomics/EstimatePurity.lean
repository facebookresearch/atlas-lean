/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EstimatePurity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact checks on the transcription of the fitted coefficients. These scores are chosen
algebraically; neither is a claim about the calibration data. -/

namespace DomainsTest.Biology.CancerGenomics.EstimatePurity

open Domains.Biology.CancerGenomics.EstimatePurity

/-- The score cancelling the intercept gives an angle of zero. -/
example : predictedTumourPurity (-6049872018 / 1467884) = 1 := by
  norm_num [predictedTumourPurity, Real.cos_zero]

/-- A score giving an angle of `π / 2` has cosine zero. -/
example : predictedTumourPurity ((Real.pi * 5000000000 - 6049872018) / 1467884) = 0 := by
  unfold predictedTumourPurity
  rw [show 0.6049872018 + 0.0001467884 * ((Real.pi * 5000000000 - 6049872018) / 1467884) =
    Real.pi / 2 by ring, Real.cos_pi_div_two]

end DomainsTest.Biology.CancerGenomics.EstimatePurity
