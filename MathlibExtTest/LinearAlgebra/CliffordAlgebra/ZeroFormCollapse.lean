/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CliffordAlgebra.ZeroFormCollapse
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Coalgebra
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic.NormNum

/-! # Tests for the Clifford algebra of the zero form -/

open ExteriorAlgebra

noncomputable section

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

-- In the rational plane the same unit's twisted action fixes the second basis vector,
-- whereas its ordinary conjugation sends that vector outside the vector space.
example :
    let V := Fin 2 → ℚ
    let v := Pi.basisFun ℚ (Fin 2)
    ∃ u : (ExteriorAlgebra ℚ V)ˣ,
      CliffordAlgebra.involute (u : ExteriorAlgebra ℚ V) * ι ℚ (v 1) * ↑u⁻¹ = ι ℚ (v 1) ∧
      (u : ExteriorAlgebra ℚ V) * ι ℚ (v 1) * ↑u⁻¹ ∉ (ι ℚ : V →ₗ[ℚ] _).range := by
  intro V v
  have hv : LinearIndependent ℚ ![v 0, v 1] := by
    convert v.linearIndependent using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨u, _, _, hu⟩ := zeroForm_ordinaryConjugation ℚ V (v 0) (v 1) hv
  exact ⟨u, (zeroForm_twistedAdjoint ℚ V).1 u _, hu⟩

-- On a rational line a vector is never a unit, but adding 1 makes it a unit.
example (v : ℚ) : ¬ IsUnit (ι ℚ v) ∧ IsUnit (1 + ι ℚ v) := by
  obtain ⟨_, _, hunit, hvec, _⟩ := zeroForm_algebra_and_units ℚ ℚ
  refine ⟨(hvec v).2, (hunit _).mpr ?_⟩
  simp [algebraMapInv_ι]
