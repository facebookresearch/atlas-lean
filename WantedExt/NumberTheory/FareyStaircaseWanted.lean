/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Farey staircases

Statements from David Harry Richman, *Lower Rational Approximations and Farey Staircases*,
INTEGERS 24 (2024), Article A37 (primary text: arXiv:2303.02935).

This module re-exports the proved statement `MetaMathlibExt.floor_gaps_inter_Iic_finite`, and any
definitions that moved with it, from
`MathlibExt.NumberTheory.FareyStaircaseFloorGapsInterIicFinite`,
along with its other imports `MathlibExt.NumberTheory.FareyStaircase`,
`MathlibExt.NumberTheory.FareyStaircaseFareyStaircaseLeFloorDiv`,
`MathlibExt.NumberTheory.FareyStaircaseFareyStaircaseSubMemIcc` and
`MathlibExt.NumberTheory.FareyStaircaseIciOneSubLogTwoSubsetClosureFloorGaps`.

The Farey staircase `A_n(x) = (1/n) Σ_{k=1}^n ⌊kx⌋/k` averages the lower rational approximations
`⌊kx⌋/k`; `B_n(x) = n A_n(x/n)` zooms in at the origin; `D_n = A_n - A_{n-1}`.
-/
module

public import MathlibExt.NumberTheory.FareyStaircase
public import MathlibExt.NumberTheory.FareyStaircaseFareyStaircaseLeFloorDiv
public import MathlibExt.NumberTheory.FareyStaircaseFareyStaircaseSubMemIcc
public import MathlibExt.NumberTheory.FareyStaircaseIciOneSubLogTwoSubsetClosureFloorGaps
public import MathlibExt.NumberTheory.FareyStaircaseFloorGapsInterIicFinite
