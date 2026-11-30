/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Zeros

@[expose] public section

open Complex
open scoped Real

namespace MathlibExtTest.NumberTheory.ModularForms.JacobiTheta.Zeros

-- The zero `(1 + i) / 2` for `τ = i`, and its translates by the lattice `ℤ + ℤi`.
example : jacobiTheta₂ ((1 + I) / 2) I = 0 := jacobiTheta₂_one_add_div_two (by simp)

example (m n : ℤ) : jacobiTheta₂ ((1 + I) / 2 + m + n * I) I = 0 :=
  (jacobiTheta₂_eq_zero_iff (by simp)).mpr ⟨m, n, rfl⟩

-- `jacobiTheta₂ 0 τ` (the one-variable theta function) does not vanish on the upper half-plane.
example {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta₂ 0 τ ≠ 0 := by
  rw [Ne, jacobiTheta₂_eq_zero_iff hτ]
  rintro ⟨m, n, h⟩
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  have hn : (n : ℝ) = -1 / 2 := by nlinarith
  have : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = -1)
  omega

-- Real points are not zeros either: `jacobiTheta₂ x τ ≠ 0` for `x ∈ ℝ`.
example {τ : ℂ} (hτ : 0 < τ.im) (x : ℝ) : jacobiTheta₂ x τ ≠ 0 := by
  rw [Ne, jacobiTheta₂_eq_zero_iff hτ]
  rintro ⟨m, n, h⟩
  have him := congrArg Complex.im h
  simp at him
  have : (2 * n : ℤ) = -1 := by
    have h2 : (2 * n + 1 : ℝ) * τ.im = 0 := by linarith
    exact_mod_cast (by linarith [(mul_eq_zero.mp h2).resolve_right hτ.ne'] : (2 * n : ℝ) = -1)
  omega

-- Every zero is simple, both as a nonvanishing derivative and as an analytic order.
example {τ z : ℂ} (hτ : 0 < τ.im) (hz : jacobiTheta₂ z τ = 0) : jacobiTheta₂' z τ ≠ 0 :=
  jacobiTheta₂'_ne_zero_of_jacobiTheta₂_eq_zero hτ hz

example {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    analyticOrderAt (jacobiTheta₂ · τ) ((1 + τ) / 2 + m + n * τ) = 1 :=
  analyticOrderAt_jacobiTheta₂_eq_one hτ ((jacobiTheta₂_eq_zero_iff hτ).mpr ⟨m, n, rfl⟩)

-- A balanced ratio: `θ(z - a₁) θ(z - a₂) / θ(z - b)²` with `a₁ + a₂ = 2b` is `ℤ + ℤτ`-periodic.
example (a₁ a₂ b z τ : ℂ) (h : a₁ + a₂ = 2 * b) :
    (∏ i, jacobiTheta₂ (z + τ - ![a₁, a₂] i) τ) / ∏ i, jacobiTheta₂ (z + τ - ![b, b] i) τ =
      (∏ i, jacobiTheta₂ (z - ![a₁, a₂] i) τ) / ∏ i, jacobiTheta₂ (z - ![b, b] i) τ :=
  jacobiTheta₂_prod_div_prod_add_left' _ _ z τ ⟨0, by simp [Fin.sum_univ_two, h]; ring⟩

-- Any theta ratio, balanced or not, is invariant under `z ↦ z + 1`; with a vanishing
-- denominator both sides are `0`.
example (a₁ a₂ b₁ b₂ z τ : ℂ) :
    (∏ i, jacobiTheta₂ (z + 1 - ![a₁, a₂] i) τ) / ∏ i, jacobiTheta₂ (z + 1 - ![b₁, b₂] i) τ =
      (∏ i, jacobiTheta₂ (z - ![a₁, a₂] i) τ) / ∏ i, jacobiTheta₂ (z - ![b₁, b₂] i) τ :=
  jacobiTheta₂_prod_div_prod_add_left _ _ z τ

end MathlibExtTest.NumberTheory.ModularForms.JacobiTheta.Zeros
