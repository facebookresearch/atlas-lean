/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Lie.DiracQuantumPoissonBracket
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing

namespace MathlibExtTest.Algebra.Lie.DiracQuantumPoissonBracket

open WantedExt.Physics

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℚ

private def twiceCommutator : Mat₂ →ₗ[ℚ] Mat₂ →ₗ[ℚ] Mat₂ :=
  let c := LinearMap.mul ℚ Mat₂ - (LinearMap.mul ℚ Mat₂).flip
  c + c

private theorem twiceCommutator_apply (x y : Mat₂) :
    twiceCommutator x y = (x * y - y * x) + (x * y - y * x) := by
  simp only [twiceCommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply']

private theorem twiceCommutator_left (x y z : Mat₂) :
    twiceCommutator (x * y) z = twiceCommutator x z * y + x * twiceCommutator y z := by
  simp only [twiceCommutator_apply]
  noncomm_ring

private theorem twiceCommutator_right (x y z : Mat₂) :
    twiceCommutator x (y * z) = twiceCommutator x y * z + y * twiceCommutator x z := by
  simp only [twiceCommutator_apply]
  noncomm_ring

private def e₀₀ : Mat₂ := Matrix.single 0 0 1
private def e₀₁ : Mat₂ := Matrix.single 0 1 1
private def e₁₀ : Mat₂ := Matrix.single 1 0 1

-- The matrix units really do not commute. Both sides of the identity are 2I, not zero.
example : e₀₁ * e₁₀ ≠ e₁₀ * e₀₁ := by decide +kernel

example : (e₀₁ * e₁₀ - e₁₀ * e₀₁) * twiceCommutator e₀₁ e₁₀ = 2 := by
  rw [twiceCommutator_apply]
  decide +kernel

example : twiceCommutator e₀₁ e₁₀ * (e₀₁ * e₁₀ - e₁₀ * e₀₁) = 2 := by
  rw [dirac_quantum_poissonBracket_identity twiceCommutator
    twiceCommutator_left twiceCommutator_right, twiceCommutator_apply]
  decide +kernel

-- Reversing just one commutator changes the sign of the product.
example : twiceCommutator e₀₁ e₁₀ * (e₁₀ * e₀₁ - e₀₁ * e₁₀) = -2 := by
  rw [twiceCommutator_apply]
  decide +kernel

-- With a different second pair, the order of the two outer factors also matters.
example : twiceCommutator e₀₁ e₁₀ * (e₀₀ * e₀₁ - e₀₁ * e₀₀) = e₀₁ + e₀₁ := by
  rw [dirac_quantum_poissonBracket_identity twiceCommutator
    twiceCommutator_left twiceCommutator_right, twiceCommutator_apply]
  decide +kernel

example : (e₀₀ * e₀₁ - e₀₁ * e₀₀) * twiceCommutator e₀₁ e₁₀ = -(e₀₁ + e₀₁) := by
  rw [twiceCommutator_apply]
  decide +kernel

end MathlibExtTest.Algebra.Lie.DiracQuantumPoissonBracket
