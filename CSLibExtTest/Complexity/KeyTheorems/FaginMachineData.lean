/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin.MachineData

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.MachineData

open MetaMathlibExt.Complexity.KeyTheorems.Fagin Sentence Polynomial

-- Horner evaluation of the coefficient list is evaluation of the polynomial.
example : hornerVal (coeffList (X ^ 2 + 2 * X + 1 : ℕ[X])) 3 = 16 := by
  rw [hornerVal_coeffList]
  simp

example : hornerVal [1, 2, 1] 3 = 16 := rfl

example : hornerVal [5, 0, 1] 2 = ∑ i ∈ Finset.range 3, [5, 0, 1].getD i 0 * 2 ^ i :=
  hornerVal_eq_sum _ _

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.MachineData
