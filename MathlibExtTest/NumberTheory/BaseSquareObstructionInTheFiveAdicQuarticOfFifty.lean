/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BaseSquareObstructionInTheFiveAdicQuarticOfFifty

example :
    letI primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
    let B := QuadraticAlgebra ℤ_[5] 2 0
    let O := QuadraticAlgebra B (5 * QuadraticAlgebra.omega) 0
    (Algebra.adjoin ℤ_[5] {(QuadraticAlgebra.omega : O)}).toSubring.toAddSubgroup.index = 25 := by
  exact MetaMathlibExt.base_square_obstruction_in_the_five_adic_quartic_of_fifty.2.2.2.2.2.2.2.2.1
