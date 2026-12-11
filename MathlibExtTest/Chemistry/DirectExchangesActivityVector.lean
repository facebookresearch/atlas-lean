/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Chemistry.DirectExchangesActivityVector
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for direct exchanges and the activity vector

The instance `A = !![1, 2; 3, 4]`, `B = !![5, 6; 7, 8]` and `f = ![9, 10]` has
`A.det = -2`: the tests check balance of the activity vector, its uniqueness, the
exchange balance, the row sums at both rows `0` and `1` with their two-term
expansions, and the single-sector balances at `i₀ = 0`, taking the value `r` at `0`
and `0` at the other index `1`.

Sources: T. Schaubroeck, *A more basic modeling framework for life cycle methods to cover
non-linear, dynamic, and integrated effects–looking beyond linear inverse modeling* (2022),
Introduction, equation (1), https://doi.org/10.3389/frsus.2022.957017, for the inverse model;
*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”, “Terminology”
and “Step 2: Life Cycle Inventory”,
https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/,
for inventory terminology. These passages do not state the uniqueness, component-sum or
single-coordinate assertions as theorems.
-/

namespace MathlibExtTest.Chemistry.DirectExchangesActivityVector

open scoped Matrix BigOperators

/-- A concrete invertible `2 × 2` inventory matrix of determinant `-2`. -/
private def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

/-- A concrete `2 × 2` exchange matrix. -/
private def B : Matrix (Fin 2) (Fin 2) ℝ := !![5, 6; 7, 8]

/-- A concrete final-demand vector. -/
private def f : Fin 2 → ℝ := ![9, 10]

/-- The determinant of `A` is `-2`, hence a unit. -/
private theorem hA : IsUnit A.det := by
  have hdet : A.det = (-2 : ℝ) := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Main instance: the balance theorem applied to `A`, `B` and `f`. -/
private theorem hmain :
    A *ᵥ (A⁻¹ *ᵥ f) = f ∧
    (∀ y : Fin 2 → ℝ, A *ᵥ y = f → y = A⁻¹ *ᵥ f) ∧
    B *ᵥ (A⁻¹ *ᵥ f) = (B * A⁻¹) *ᵥ f ∧
    (∀ k : Fin 2, (B *ᵥ (A⁻¹ *ᵥ f)) k = ∑ j, B k j * (A⁻¹ *ᵥ f) j) ∧
    ∀ (r : ℝ) (i₀ : Fin 2),
      (Pi.single i₀ r : Fin 2 → ℝ) i₀ = r ∧
      (∀ i : Fin 2, i ≠ i₀ → (Pi.single i₀ r : Fin 2 → ℝ) i = 0) ∧
      A *ᵥ (A⁻¹ *ᵥ (Pi.single i₀ r : Fin 2 → ℝ)) = Pi.single i₀ r :=
  MathlibExt.Chemistry.directExchanges_activityVector 2 2 A B f hA

/-- Balance: `A` applied to the activity vector recovers `f`. -/
private theorem test_balance : A *ᵥ (A⁻¹ *ᵥ f) = f := hmain.1

/-- Uniqueness: every solution of `A *ᵥ y = f` is the activity vector. -/
private theorem test_unique (y : Fin 2 → ℝ) (hy : A *ᵥ y = f) : y = A⁻¹ *ᵥ f :=
  hmain.2.1 y hy

/-- Exchange balance for the concrete instance. -/
private theorem test_exchange : B *ᵥ (A⁻¹ *ᵥ f) = (B * A⁻¹) *ᵥ f := hmain.2.2.1

/-- Row sum at the first exchange row. -/
private theorem test_row_zero :
    (B *ᵥ (A⁻¹ *ᵥ f)) 0 = ∑ j, B 0 j * (A⁻¹ *ᵥ f) j :=
  hmain.2.2.2.1 0

/-- Row sum at the second exchange row. -/
private theorem test_row_one :
    (B *ᵥ (A⁻¹ *ᵥ f)) 1 = ∑ j, B 1 j * (A⁻¹ *ᵥ f) j :=
  hmain.2.2.2.1 1

/-- The first exchange entry is the explicit two-term sum. -/
private theorem test_row_zero_sum :
    (B *ᵥ (A⁻¹ *ᵥ f)) 0 = B 0 0 * (A⁻¹ *ᵥ f) 0 + B 0 1 * (A⁻¹ *ᵥ f) 1 := by
  rw [hmain.2.2.2.1 0, Fin.sum_univ_two]

/-- The second exchange entry is the explicit two-term sum. -/
private theorem test_row_one_sum :
    (B *ᵥ (A⁻¹ *ᵥ f)) 1 = B 1 0 * (A⁻¹ *ᵥ f) 0 + B 1 1 * (A⁻¹ *ᵥ f) 1 := by
  rw [hmain.2.2.2.1 1, Fin.sum_univ_two]

/-- Single-sector demand recovers its value at its own sector. -/
private theorem test_single_same (r : ℝ) :
    (Pi.single (0 : Fin 2) r : Fin 2 → ℝ) 0 = r :=
  (hmain.2.2.2.2 r 0).1

/-- Single-sector demand vanishes off its sector. -/
private theorem test_single_ne (r : ℝ) :
    (Pi.single (0 : Fin 2) r : Fin 2 → ℝ) 1 = 0 :=
  (hmain.2.2.2.2 r 0).2.1 1 (by decide)

/-- Balance holds for single-sector demand. -/
private theorem test_single_balance (r : ℝ) :
    A *ᵥ (A⁻¹ *ᵥ (Pi.single (0 : Fin 2) r : Fin 2 → ℝ)) = Pi.single 0 r :=
  (hmain.2.2.2.2 r 0).2.2

end MathlibExtTest.Chemistry.DirectExchangesActivityVector
