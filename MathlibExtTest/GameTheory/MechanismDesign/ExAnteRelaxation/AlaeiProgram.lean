/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiProgram
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- The normalized constraint is genuinely feasible for the analytic upper bound.
example : IsTriangularAPBound alaeiRho := isTriangularAPBound_alaeiRho
-- The exact finite four-buyer certificate rules out the factor two.
example : (238 : ℝ) / 100 < alaeiRho :=
  lowerBound_four_of_isTriangularAPBound isTriangularAPBound_alaeiRho
