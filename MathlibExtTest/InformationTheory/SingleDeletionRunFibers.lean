/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleDeletionRunFibers
import Mathlib.Tactic

/-! # Equal words after a single deletion -/

open MathlibExt.InformationTheory.SingleDeletionRunFibers Finset
namespace SingleDeletionRunFibersTest
-- Removing a letter of 00100 has three distinct observations. Removing either zero from
-- one run gives the same word, but removing a zero from a different run does not.
private def w : Fin 5 → Bool := ![false,false,true,false,false]
example : Fin.removeNth 0 w = Fin.removeNth 1 w ∧ Fin.removeNth 1 w ≠ Fin.removeNth 3 w ∧
    (seen w 4).card = 3 := by decide +kernel
end SingleDeletionRunFibersTest
