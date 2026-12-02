/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.CoOrientationalOrder

/-!
# Tests for the orientational and co-orientational order parameters
-/

open Real
open Domains.Biology.Biochemistry.CoOrientationalOrder

/-- A single fiber is aligned: `OOP = 1`. -/
example (φ : ℝ) : orientationalOrderParameter ![φ] = 1 :=
  (orientationalOrderParameter_eq_one_iff _).2 ⟨φ, fun i ↦ ⟨0, by fin_cases i; simp⟩⟩

/-- Fibers at `0` and `π / 2` are evenly spread (`n = 2`): `OOP = 0`. -/
example : orientationalOrderParameter ![0, π / 2] = 0 := by
  convert orientationalOrderParameter_evenlySpaced (n := 2) le_rfl 0 using 2
  funext i
  fin_cases i <;> simp

/-- Fibers at `0` and `π / 4`: `⟨cos 2φᵢ⟩ = ⟨sin 2φᵢ⟩ = 1 / 2`, so `OOP = √(1 / 2)`. -/
example : orientationalOrderParameter ![0, π / 4] = √(1 / 2) := by
  rw [orientationalOrderParameter_eq_sqrt, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  simp [Fin.sum_univ_two, show 2 * (π / 4) = π / 2 by ring]
  norm_num

/-- Three evenly spread fibers are isotropic: `OOP = 0`. -/
example (φ₀ : ℝ) :
    orientationalOrderParameter (fun i : Fin 3 ↦ φ₀ + (i : ℕ) * π / 3) = 0 :=
  orientationalOrderParameter_evenlySpaced (by norm_num) φ₀

/-- One fiber along `(1, 0)` has mean order tensor `diag(1, -1)`. -/
example : meanOrderTensor (fun _ : Fin 1 ↦ pseudoVector 0) = !![1, 0; 0, -1] := by
  rw [meanOrderTensor_pseudoVector (fun _ ↦ 0)]
  simp

/-- Flipping one pseudo-vector, `φ ↦ φ + π`, leaves `OOP` unchanged. -/
example (φ ψ : ℝ) :
    orientationalOrderParameter ![φ + π, ψ] = orientationalOrderParameter ![φ, ψ] :=
  orientationalOrderParameter_of_eq_smul (ε := ![-1, 1]) (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp [pseudoVector_add_pi])

/-- The relative orientation of `(1, 0)` and `(0, 1)` is `(cos (π / 2), sin (π / 2)) = (0, 1)`. -/
example : relativeField ![0] ![π / 2] 0 = ![0, 1] := by
  rw [relativeField_eq]
  simp

/-- Perpendicular families are perfectly co-oriented: `βᵢ = αᵢ + π / 2` gives `COOP = 1`. -/
example {n : ℕ} [NeZero n] (α : Fin n → ℝ) :
    coOrientationalOrderParameter α (fun i ↦ α i + π / 2) = 1 := by
  rw [coOrientationalOrderParameter_eq, orientationalOrderParameter_eq_one_iff]
  exact ⟨π / 2, fun i ↦ ⟨0, by simp⟩⟩

/-- Two families correlated in two ways (Drew et al., Theorem 5): `p = (a, -a)` and
`q = (a + π / 2, -a)` have relative angles `π / 2` and `0`, so `COOP = 0`. -/
example (a : ℝ) : coOrientationalOrderParameter ![a, -a] ![a + π / 2, -a] = 0 := by
  rw [coOrientationalOrderParameter_eq, orientationalOrderParameter_eq_sqrt,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp [Fin.sum_univ_two, show (2 : ℝ) * (π / 2) = π by ring]

/-- Rotating every `qᵢ` by `ν` leaves `COOP` unchanged. -/
example {n : ℕ} [NeZero n] (α β : Fin n → ℝ) (ν : ℝ) :
    coOrientationalOrderParameter α (fun i ↦ β i + ν) = coOrientationalOrderParameter α β :=
  coOrientationalOrderParameter_of_eq_rotation (μ := 0) (ν := ν)
    (fun i ↦ by rw [planarRotation_mulVec_pseudoVector, add_zero])
    (fun i ↦ by rw [planarRotation_mulVec_pseudoVector])
