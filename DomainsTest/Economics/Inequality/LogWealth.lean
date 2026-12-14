/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Inequality.LogWealth
import Mathlib.Tactic.NormNum

/-!
# Tests for log wealth with idiosyncratic returns and random lifetimes

* With `δ = 1`, `a₀ = 1` and `b₀ = 2`, `Γ(s) = 2 s² - s - 1` has the roots `1` and `-1/2`.
* The stationary-density predicate unfolds to its specification.
* A stationary density is nonnegative and integrates to one; in particular the zero function is
  no stationary density.
-/

@[expose] public section

open MeasureTheory WantedExt.Economics.LogWealthWanted

namespace DomainsTest.Economics.Inequality.LogWealth

example : gamma 1 1 2 1 = 0 := by
  norm_num [gamma]

example : gamma 1 1 2 (-1 / 2) = 0 := by
  norm_num [gamma]

example : gamma 1 1 2 0 = -1 := by
  norm_num [gamma]

-- The predicate is the specification of its docstring.
example (δ a₀ b₀ x₀ : ℝ) (hδ : 0 < δ) (hb₀ : 0 < b₀) (f : ℝ → ℝ) :
    (stationary_density δ a₀ b₀ x₀ hδ hb₀).1 f ↔
      (∀ x : ℝ, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x : ℝ, f x ∂volume) = 1 ∧ Continuous f ∧
        ContDiffOn ℝ 2 f ({x₀}ᶜ : Set ℝ) ∧
        ∃ dLeft dRight : ℝ,
          HasDerivWithinAt f dLeft (Set.Iic x₀) x₀ ∧ HasDerivWithinAt f dRight (Set.Ici x₀) x₀ ∧
          (∀ x : ℝ, x ≠ x₀ →
            (1 / 2 : ℝ) * b₀ ^ 2 * deriv (deriv f) x - a₀ * deriv f x - δ * f x = 0) ∧
          (1 / 2 : ℝ) * b₀ ^ 2 * (dRight - dLeft) = -δ :=
  (stationary_density δ a₀ b₀ x₀ hδ hb₀).2 f

/-- A stationary density of log wealth is nonnegative and integrates to one. -/
theorem nonneg_and_integral_eq_one {δ a₀ b₀ x₀ : ℝ} {hδ : 0 < δ} {hb₀ : 0 < b₀} {f : ℝ → ℝ}
    (hf : (stationary_density δ a₀ b₀ x₀ hδ hb₀).1 f) :
    (∀ x, 0 ≤ f x) ∧ (∫ x : ℝ, f x ∂volume) = 1 := by
  obtain ⟨h0, -, h1, -⟩ := ((stationary_density δ a₀ b₀ x₀ hδ hb₀).2 f).1 hf
  exact ⟨h0, h1⟩

-- The zero function integrates to zero, so it is no stationary density.
example (δ a₀ b₀ x₀ : ℝ) (hδ : 0 < δ) (hb₀ : 0 < b₀) :
    ¬ (stationary_density δ a₀ b₀ x₀ hδ hb₀).1 (fun _ => 0) := by
  intro h
  have := (nonneg_and_integral_eq_one h).2
  simp at this

end DomainsTest.Economics.Inequality.LogWealth
