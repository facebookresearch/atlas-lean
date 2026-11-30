/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.QuantumCodeParameters
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for exact quantum code parameters

On one qubit the full space has dimension two. Its projector is the identity, so the only
weight-zero error compresses to the identity. The weight-one bit flip exchanges the two basis
states, so its compression has a nonzero off-diagonal entry and is not a scalar multiple of the
projector. The expected distance is therefore one, not zero or two.
-/

namespace Cslib.CodingTheory.QuantumCode.Tests

open scoped Matrix
open Cslib.CodingTheory.CSS Matrix

local notation "Bits" => (Fin 1 → ZMod 2)
local notation "Operator" => Matrix Bits Bits ℂ
local notation "Full" => (⊤ : Submodule ℂ (Bits → ℂ))

private theorem full_dim : Module.finrank ℂ Full = 2 := by
  simp [Module.finrank_fintype_fun_eq_card]

private theorem range_one : LinearMap.range (Matrix.toLin' (1 : Operator)) = Full := by simp

-- The label of X is nonzero on the only qubit.
private theorem weight_X : pauliWeight (1 : Bits) 0 = 1 := by
  rw [pauliWeight_eq_hammingNorm]
  decide

-- On the full space the (1, 0) entry is one for X and zero for any scalar matrix.
private theorem X_not_scalar (c : ℂ) : (1 : Operator) * pauli 1 0 * 1 ≠ c • (1 : Operator) := by
  intro h
  have hentry := congrArg (fun M : Operator => M 1 0) h
  have hX : pauli (1 : Bits) 0 1 0 = 1 := by
    change Matrix.col (pauli (1 : Bits) 0) 0 1 = 1
    rw [← Matrix.mulVec_single_one, pauli_mulVec_apply]
    simp [add_self_eq_zero, sign_zero]
  have hne : (1 : Bits) ≠ 0 := by decide
  simp [hX, hne] at hentry

example : IsNKDQuantumCode 1 1 1 Full := by
  apply (isNKDQuantumCode_iff (k := 1) (d := 1) conjTranspose_one (one_mul _)
    range_one).mpr
  exact ⟨le_rfl, le_rfl, le_rfl, full_dim, hasDistanceAtLeast_one (one_mul _),
    1, 0, weight_X, X_not_scalar⟩

example : ¬ IsNKDQuantumCode 1 1 0 Full := by
  intro h
  have hpos := ((isNKDQuantumCode_iff conjTranspose_one (one_mul _) range_one).mp h).2.2.1
  omega

example : ¬ IsNKDQuantumCode 1 1 2 Full := by
  intro h
  obtain ⟨_, _, _, _, _, a, b, hw, _⟩ :=
    (isNKDQuantumCode_iff conjTranspose_one (one_mul _) range_one).mp h
  have hle : pauliWeight a b ≤ 1 := by
    rw [pauliWeight_eq_hammingNorm]
    simpa using (hammingNorm_le_card_fintype (x := fun i => (a i, b i)))
  omega

example : ¬ IsNKDQuantumCode 1 2 1 Full := by
  intro h
  have hdim := ((isNKDQuantumCode_iff conjTranspose_one (one_mul _) range_one).mp h).2.2.2.1
  rw [full_dim] at hdim
  norm_num at hdim

-- A one-state code is not assigned a distance by the [[n, k, d]] convention used here.
example (d : ℕ) :
    ¬ IsNKDQuantumCode 1 0 d
      (LinearMap.range (Matrix.toLin' (Matrix.single (0 : Bits) (0 : Bits) (1 : ℂ)))) := by
  let P : Operator := Matrix.single 0 0 1
  have hP : Pᴴ = P := by simp [P]
  have hPP : P * P = P := by simp [P, Matrix.single_mul_single_same]
  intro h
  have hk := ((isNKDQuantumCode_iff hP hPP rfl).mp h).2.1
  omega

-- Client: an arbitrary use of the exact-distance API need not supply a projector.
example : ∃ d ≤ 1, IsNKDQuantumCode 1 1 d Full :=
  exists_isNKDQuantumCode Full le_rfl full_dim

end Cslib.CodingTheory.QuantumCode.Tests
