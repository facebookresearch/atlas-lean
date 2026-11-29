/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Basis.FiniteLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Clearing two different rational denominators in one integral lattice

The ℤ-linear map on ℤ² sends the two standard generators to (1/2,0) and
(0,1/3). A single nonzero integral scalar puts its entire image in ℤ².
The explicit scalar 6 also clears both vectors, which initially lie outside
that lattice.
-/

@[expose] public section
noncomputable section
namespace MathlibExtTest.FiniteLattice

abbrev V := Fin 2 → ℚ
abbrev M := Fin 2 → ℤ

def image : M →ₗ[ℤ] V where
  toFun x := ![(x 0 : ℚ) / 2, (x 1 : ℚ) / 3]
  map_add' x y := by ext i; fin_cases i <;> simp [add_div]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_div_assoc]

abbrev lattice : Submodule ℤ V :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin 2)))

example : ∃ a : ℤ, a ≠ 0 ∧ ∀ x : M, a • image x ∈ lattice :=
  (Pi.basisFun ℚ (Fin 2)).exists_scalar_image_mem_span image

example :
    (6 : ℤ) • image ![1, 0] = ![(3 : ℚ), 0] ∧
      (6 : ℤ) • image ![0, 1] = ![(0 : ℚ), 2] := by
  constructor <;> ext i <;> fin_cases i <;> norm_num [image]

example : image ![1, 0] ∉ lattice ∧ image ![0, 1] ∉ lattice := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := ((Pi.basisFun ℚ (Fin 2)).mem_span_iff_repr_mem ℤ _).mp h 0
    have hhalf : (a : ℚ) = 1 / 2 := by simpa [image] using ha
    have hmul : (a : ℚ) * 2 = 1 := by rw [hhalf]; norm_num
    have hint : a * 2 = 1 := by exact_mod_cast hmul
    omega
  · intro h
    obtain ⟨a, ha⟩ := ((Pi.basisFun ℚ (Fin 2)).mem_span_iff_repr_mem ℤ _).mp h 1
    have hthird : (a : ℚ) = 1 / 3 := by simpa [image] using ha
    have hmul : (a : ℚ) * 3 = 1 := by rw [hthird]; norm_num
    have hint : a * 3 = 1 := by exact_mod_cast hmul
    omega

end MathlibExtTest.FiniteLattice
