/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SquarePackingSideSumErdosProblem106Wanted

namespace MathlibExt.Geometry.SquarePackingSideSumErdosProblem106Wanted

/-- The statement is proved and available under its name. -/
example : ¬ squarePackingConjecture := squarePackingConjecture_refuted

/-- The packing has seventeen squares of positive side, one of them tilted. -/
example : ∀ i : Fin 17, 0 < (Packing.data i).s := Packing.data_s_pos

/-- The total side length of the packing exceeds `4`. -/
example : 4 < ∑ i : Fin 17, (Packing.data i).s := by
  rw [Packing.data_sum]
  norm_num

end MathlibExt.Geometry.SquarePackingSideSumErdosProblem106Wanted
