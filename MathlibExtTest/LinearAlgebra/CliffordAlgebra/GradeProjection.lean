/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CliffordAlgebra.GradeProjection
import Mathlib.Tactic.NormNum

/-! # Tests for Clifford grade projection -/

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
  [FiniteDimensional K V] (Q : QuadraticForm K V)

-- Orthogonal vector factors give a pure bivector. Grade involution fixes it; reversion negates it.
example (a b : V) (hab : Q.IsOrtho a b) :
    let B := ι Q a * ι Q b
    gradeProjection Q 2 B = B ∧ gradeProjection Q 0 B = 0 ∧ involute B = B ∧ reverse B = -B := by
  intro B
  have hword := equivExterior_prod_of_pairwise_orthogonal Q [a, b] (by simpa using hab)
  have hB : equivExterior Q B ∈ ⋀[K]^2 V := by
    rw [show equivExterior Q B = ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b by
      simpa [B] using hword]
    have h := ExteriorAlgebra.ιMulti_range K 2 (M := V) ⟨![a, b], rfl⟩
    simpa [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail] using h
  have pr := (grade_decomposition Q).2.2.1
  obtain ⟨hi, hr, _⟩ := grade_involutions Q 2 B hB
  exact ⟨by simpa using pr 2 2 B hB, by simpa using pr 0 2 B hB,
    by simpa using hi, by simpa [Nat.choose] using hr⟩

-- A repeated vector instead has a scalar square; the grade-two projection must kill it.
example (a : V) :
    gradeProjection Q 0 (ι Q a * ι Q a) = algebraMap K _ (Q a) ∧
    gradeProjection Q 2 (ι Q a * ι Q a) = 0 := by
  rw [ι_sq_scalar]
  have h0 : equivExterior Q (algebraMap K _ (Q a)) ∈ ⋀[K]^0 V := by
    simp only [equivExterior, changeFormEquiv_apply, changeForm_algebraMap]
    change algebraMap K (ExteriorAlgebra K V) (Q a) ∈ (LinearMap.range (ExteriorAlgebra.ι K)) ^ 0
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨_, rfl⟩
  have pr := (grade_decomposition Q).2.2.1
  exact ⟨by simpa using pr 0 0 _ h0, by simpa using pr 2 0 _ h0⟩

-- On a trivector, Clifford conjugation and reversion have opposite signs.
example (v : Fin 3 → V) :
    let T := (equivExterior Q).symm (ExteriorAlgebra.ιMulti K 3 v)
    reverse T = -T ∧ star T = T := by
  intro T
  have hT : equivExterior Q T ∈ ⋀[K]^3 V := by
    rw [show equivExterior Q T = _ from (equivExterior Q).apply_symm_apply _]
    exact ExteriorAlgebra.ιMulti_range K 3 ⟨v, rfl⟩
  obtain ⟨_, hr, hc⟩ := grade_involutions Q 3 T hT
  norm_num [Nat.choose] at hr hc
  exact ⟨hr, hc⟩
