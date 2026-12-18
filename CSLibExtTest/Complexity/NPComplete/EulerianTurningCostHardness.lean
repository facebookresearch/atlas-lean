/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EulerianTurningCostHardness
import CSLibExt.Complexity.NPComplete.EulerianTurningCostHardness.Internal.Stream

/-! Tests of the reduction from SAT to the zero-cost Eulerian circuit problem and of its flower
instance. -/

namespace CSLibExtTest.EulerianTurningCostHardness

open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.SatReduction

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec zeroOneEulerianTurningCostDec :=
  satDec_polyManyOneRed_zeroOneEulerianTurningCostDec

-- The empty formula: the apex, one variable vertex and its two apex edges, with no costs.
example : inst [] 1 = (2, [(1, 0), (1, 0)], [], 0, 1) := rfl

-- One clause with the positive literal `x₀`: a petal to the clause vertex `2` and two apex
-- edges, and a cost of `1` on each pairing of positions two apart around the vertex of `x₀`.
example : inst [[some true]] 1 =
    (3, [(1, 2), (1, 2), (1, 0), (1, 0)], [(1, 0, 2, 1, 1), (1, 1, 3, 1, 1)], 0, 1) := rfl

-- A clause with `x₀` and `¬x₀`: two petals separated by single apex edges.
example : edges [[some true], [some false]] 1 =
    [(1, 2), (1, 2), (1, 0), (1, 3), (1, 3), (1, 0)] := rfl

-- An empty slot leaves the variable out of the clause.
example : edges [[none, some false]] 2 = [(1, 0), (1, 0), (2, 3), (2, 3), (2, 0), (2, 0)] := rfl

-- The flower instance has 0/1 costs and a zero-cost Eulerian circuit exactly when the formula
-- is satisfiable.
example : ((inst [[some true]] 1).IsZeroOne ∧ (inst [[some true]] 1).IsYes) ↔
    ∃ a, Cslib.Complexity.DenseSAT.cnfSat [[some true]] a :=
  isZeroOne_and_isYes_inst_iff _ _ (by simp) Nat.one_pos

-- The token stream of the empty formula, with numbers in unary.
example : toks [] 1 = [.num 2, .num 1, .num 0, .itm, .num 1, .num 0, .itm, .sec, .sec] := rfl

end CSLibExtTest.EulerianTurningCostHardness
