/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.QcqsMatchingLimits
import Batteries.Tactic.Lint

/-! Tests of the empty matching diagram and the projections of a positive-degree matching map. -/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.GeneralArcCoverModels
open MathlibExt.AlgebraicGeometry.GeneralArcHypercoverModels

noncomputable section

variable {X : QcqsScheme} (H : SimplicialObject (Over X))

local instance (n : ℕ) : HasLimit (matchingDiagram H n) := native_qcqs_matching_limits H n

-- The empty matching diagram has the terminal object of the slice as its limit.
example : IsTerminal (matchingObject H 0) := by
  letI : IsEmpty (MatchingIndex 0) := ⟨fun a ↦ Nat.not_lt_zero _ a.right.property⟩
  exact isLimitEquivIsTerminalOfIsEmpty (Over X) (limit.cone (matchingDiagram H 0))
    (limit.isLimit _)

-- Every projection of the relative matching map recovers the original simplicial structure map.
example (n : ℕ) (a : MatchingIndex (n + 1)) :
    matchingMap H (n + 1) ≫ limit.π (matchingDiagram H (n + 1)) a = H.map a.hom :=
  limit.lift_π (matchingCone H (n + 1)) a

#print axioms MathlibExt.AlgebraicGeometry.GeneralArcHypercoverModels.native_qcqs_matching_limits
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.QcqsMatchingLimits
