/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPath

namespace MetaMathlibExt

-- Three equal preferences need the full backward allowance of two spots.
example : IsNaplesParkingFunction 2 ![3, 3, 3] ∧
    ¬ IsNaplesParkingFunction 1 ![3, 3, 3] := by
  decide

-- The first negative prefix has height -1. Returning to zero is not enough;
-- the first positive height is four steps after the first negative prefix.
example :
    latticeHeight (preferencePath ![3, 3, 3]) 1 = -1 ∧
      latticeHeight (preferencePath ![3, 3, 3]) 2 = -2 ∧
      latticeHeight (preferencePath ![3, 3, 3]) 3 = -1 ∧
      latticeHeight (preferencePath ![3, 3, 3]) 4 = 0 ∧
      latticeHeight (preferencePath ![3, 3, 3]) 5 = 1 := by
  decide +kernel

example : IsNaplesParkingFunction 0 ![1, 2, 2] := by
  decide

example : IsNaplesParkingFunction 0 (Fin.elim0 : Fin 0 → ℕ) := by
  decide

end MetaMathlibExt
