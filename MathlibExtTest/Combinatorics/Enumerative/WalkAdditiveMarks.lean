/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WalkAdditiveMarks
import Mathlib.Data.Fin.VecNotation

/-! Regressions for the formal inverse with signed, two-coordinate marks. -/

namespace MetaMathlibExt.WalkSeries

open PowerSeries

private def weights : Matrix Bool Bool ℤ
  | false, false => 2
  | false, true => 3
  | true, false => 5
  | true, true => 0

private def marks : Bool → Bool → Fin 2 → ℤ
  | false, false => ![-1, 2]
  | false, true => ![3, -4]
  | true, false => ![-5, 8]
  | true, true => ![9, 9]

-- An empty walk contributes the identity monomial only at equal endpoints.
example : (coeff 0 ((kernel (markedMatrix weights marks))⁻¹ false false)).coeff
    (![0, 0] : Fin 2 → ℤ) = 1 := by
  rw [coeff_markedResolvent]
  decide +kernel

example : (coeff 0 ((kernel (markedMatrix weights marks))⁻¹ false true)).coeff
    (![0, 0] : Fin 2 → ℤ) = 0 := by
  rw [coeff_markedResolvent]
  decide +kernel

-- The two directions have different signed marks and different weights.
example : (coeff 1 ((kernel (markedMatrix weights marks))⁻¹ false true)).coeff
    (![3, -4] : Fin 2 → ℤ) = 3 := by
  rw [coeff_markedResolvent]
  decide +kernel

example : (coeff 1 ((kernel (markedMatrix weights marks))⁻¹ true false)).coeff
    (![-5, 8] : Fin 2 → ℤ) = 5 := by
  rw [coeff_markedResolvent]
  decide +kernel

-- A mark on an absent edge does not create a term.
example : (coeff 1 ((kernel (markedMatrix weights marks))⁻¹ true true)).coeff
    (![9, 9] : Fin 2 → ℤ) = 0 := by
  rw [coeff_markedResolvent]
  decide +kernel

-- The two walks false-false-false and false-true-false reach the same mark.
-- Their weights 2·2 and 3·5 must add in the same Laurent coefficient.
example : (coeff 2 ((kernel (markedMatrix weights marks))⁻¹ false false)).coeff
    (![-2, 4] : Fin 2 → ℤ) = 19 := by
  rw [coeff_markedResolvent]
  decide +kernel

-- A different endpoint has a different total mark; reversing the sign of
-- the second coordinate gives zero rather than identifying both marks.
example : (coeff 2 ((kernel (markedMatrix weights marks))⁻¹ false true)).coeff
    (![2, -2] : Fin 2 → ℤ) = 6 := by
  rw [coeff_markedResolvent]
  decide +kernel

example : (coeff 2 ((kernel (markedMatrix weights marks))⁻¹ false true)).coeff
    (![2, 2] : Fin 2 → ℤ) = 0 := by
  rw [coeff_markedResolvent]
  decide +kernel

-- In the unmarked resolvent the coefficient is an ordinary matrix power.
example : coeff 2 ((kernel weights)⁻¹ false false) = 19 := by
  rw [← powers_eq_inv, coeff_powers]
  decide +kernel

-- The adjugate quotient must use transposed cofactors. The asymmetric
-- degree-two entries distinguish the requested orientation from its reverse.
example :
    let Q := invOfUnit (kernel weights).det 1 • (kernel weights).adjugate
    coeff 2 (Q false true) = 6 ∧ coeff 2 (Q true false) = 10 := by
  dsimp only
  rw [← powers_eq_adjugate]
  simp only [coeff_powers]
  decide +kernel

end MetaMathlibExt.WalkSeries
