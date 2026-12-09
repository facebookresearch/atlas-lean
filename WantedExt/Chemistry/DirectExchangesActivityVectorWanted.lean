/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Direct exchanges and the activity vector -/

namespace WantedExt.Chemistry

open scoped Matrix BigOperators

/-- **Balance and row sums for an invertible inventory matrix.**
For natural numbers `n` and `e`, let `A` be a real `n × n` matrix with `IsUnit A.det`,
`B` a real `e × n` matrix, and `f` a real vector indexed by `Fin n`.
Write `x = A⁻¹ *ᵥ f`. Then `A *ᵥ x = f`, and every `y` satisfying `A *ᵥ y = f` equals `x`.
Moreover `B *ᵥ x = (B * A⁻¹) *ᵥ f`, and its entry at `k : Fin e` is `∑ j, B k j * x j`.
For each `r : ℝ` and `i₀ : Fin n`, put `d = Pi.single i₀ r`. Then `d i₀ = r`,
`d i = 0` for `i ≠ i₀`, and `A *ᵥ (A⁻¹ *ᵥ d) = d`.

Sources: T. Schaubroeck, *A more basic modeling framework for life cycle methods to cover
non-linear, dynamic, and integrated effects–looking beyond linear inverse modeling* (2022),
Introduction, equation (1), https://doi.org/10.3389/frsus.2022.957017, for the inverse model;
*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”, “Terminology”
and “Step 2: Life Cycle Inventory”,
https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/,
for inventory terminology. These passages do not state the uniqueness, component-sum or
single-coordinate assertions as theorems. -/
public theorem_wanted directExchanges_activityVector
    (n e : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin e) (Fin n) ℝ)
    (f : Fin n → ℝ) (hA : IsUnit A.det) :
    A *ᵥ (A⁻¹ *ᵥ f) = f ∧
    (∀ y : Fin n → ℝ, A *ᵥ y = f → y = A⁻¹ *ᵥ f) ∧
    B *ᵥ (A⁻¹ *ᵥ f) = (B * A⁻¹) *ᵥ f ∧
    (∀ k : Fin e, (B *ᵥ (A⁻¹ *ᵥ f)) k = ∑ j, B k j * (A⁻¹ *ᵥ f) j) ∧
    ∀ (r : ℝ) (i₀ : Fin n),
      (Pi.single i₀ r : Fin n → ℝ) i₀ = r ∧
      (∀ i : Fin n, i ≠ i₀ → (Pi.single i₀ r : Fin n → ℝ) i = 0) ∧
      A *ᵥ (A⁻¹ *ᵥ (Pi.single i₀ r : Fin n → ℝ)) = Pi.single i₀ r

end WantedExt.Chemistry
