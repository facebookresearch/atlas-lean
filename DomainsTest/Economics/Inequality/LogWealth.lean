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
* With `δ = 1/2`, `a₀ = 0`, `b₀ = 1` and `x₀ = 0`, the roots of `Γ` are `1` and `-1`, and the
  double exponential theorem makes the Laplace density `e^{-|x|} / 2` a stationary density.
-/

@[expose] public section

open MeasureTheory Real WantedExt.Economics.LogWealthWanted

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

-- The Laplace density is the stationary density for `δ = 1/2`, `a₀ = 0`, `b₀ = 1` and `x₀ = 0`.
example : (stationary_density (1 / 2) 0 1 0 (by norm_num) one_pos).1 fun x => exp (-|x|) / 2 := by
  obtain ⟨φ₁, φ₂, h₁, h₂, -, -, hroots, -, hiff⟩ :=
    Domains.Economics.LogWealth.exists_roots_and_stationary_density_iff (1 / 2) 0 1 0 (by norm_num)
      one_pos
  have e₁ : φ₁ = 1 := by
    rcases hroots 1 (by norm_num [gamma]) with h | h <;> linarith
  have e₂ : φ₂ = -1 := by
    rcases hroots (-1) (by norm_num [gamma]) with h | h <;> linarith
  subst e₁ e₂
  rw [hiff]
  funext x
  split_ifs with hx
  · rw [abs_of_nonpos hx]
    norm_num
    ring_nf
  · rw [abs_of_pos (not_le.mp hx)]
    norm_num
    ring_nf

end DomainsTest.Economics.Inequality.LogWealth
