/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusFiveCuspTransport
import Mathlib.Tactic

#print axioms MathlibExt.NumberTheory.minus_five_cusp_transport

namespace MinusFiveCuspTransportTest

open Matrix
open scoped MatrixGroups

local notation "s" => (Zsqrtd.sqrtd : Zsqrtd (-5))

-- The quadratic witness has determinant one and sends `(3, 1 - s)` to `(1 - s, 3)`, which
-- satisfies `(1 + s) * (1 - s) = 2 * 3`, the cross-product equation with `(2, 1 + s)`.
example : (!![-2*s, -4+s; 4-s, -4-s] : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))).det = 1 ∧
    (!![-2*s, -4+s; 4-s, -4-s] : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) *ᵥ ![3, 1-s] =
      ![1-s, 3] ∧ (1+s) * (1-s) = 2 * 3 := by
  refine ⟨by rw [det_fin_two]; decide, ?_, by decide⟩
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> decide

-- No integral determinant-one matrix carries `[3 : 1 - s]` to `[2 : 1 + s]`.
example : ¬∃ g : SL(2, ℤ), (1+s) * (3 * (g 0 0 : Zsqrtd (-5)) + (1-s) * (g 0 1 : Zsqrtd (-5))) =
    2 * (3 * (g 1 0 : Zsqrtd (-5)) + (1-s) * (g 1 1 : Zsqrtd (-5))) :=
  MathlibExt.NumberTheory.minus_five_cusp_transport.2.1

-- The integral swap has determinant `-1` and sends `(3, 1 - s)` to `(1 - s, 3)`.
example : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧
    ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (Zsqrtd (-5)))) *ᵥ
      ![3, 1-s] = ![1-s, 3] := by
  refine ⟨by decide, ?_⟩
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

end MinusFiveCuspTransportTest
