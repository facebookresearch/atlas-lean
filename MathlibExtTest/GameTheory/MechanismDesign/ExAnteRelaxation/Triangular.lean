/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Triangular
import Mathlib.Tactic.NormNum

/-! # Lower certificates for the triangular program -/

open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- No constant below `2.38` bounds the triangular program; in particular `2` does not.
example : ¬ IsTriangularAPBound 2 := fun h => by
  have := lowerBound_four_of_isTriangularAPBound h
  norm_num at this

example {c : ℝ} (hc : IsTriangularAPBound c) : 2 ≤ c := two_le_of_isTriangularAPBound hc
