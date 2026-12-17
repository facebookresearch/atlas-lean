/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.DirectionalDiagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Tests for directional diagonals -/

open MathlibExt.Combinatorics

namespace MathlibExtTest.Combinatorics.Enumerative.DirectionalDiagonal

/-- The coefficient at `n` is the coefficient of `H` at any exponent vector `k` with
`kᵢ = n uᵢ`, over any semiring and in any set of variables. -/
example {σ R : Type*} [Semiring R] (H : MvPowerSeries σ R) (u : σ → ℝ) (n : ℕ) (k : σ →₀ ℕ)
    (hk : ∀ i, (k i : ℝ) = (n : ℝ) * u i) :
    PowerSeries.coeff n (directionalDiagonalSeries H u) = MvPowerSeries.coeff k H :=
  coeff_directionalDiagonalSeries H u n k hk

/-- The wanted directional diagonal is the general one. -/
example (d : ℕ) (hd : 1 ≤ d) (H : MvPowerSeries (Fin d) ℂ) (u : Fin d → ℝ) :
    (directionalDiagonal d hd H u).1 = directionalDiagonalSeries H u :=
  rfl

/-- The main diagonal of `x₀ x₁` has coefficient `1` at `t`. -/
example : PowerSeries.coeff 1 (directionalDiagonalSeries
    (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) fun _ => 1) = 1 := by
  rw [coeff_directionalDiagonalSeries _ _ 1 (Finsupp.single 0 1 + Finsupp.single 1 1)
    (fun i => by fin_cases i <;> simp)]
  rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
    MvPowerSeries.coeff_monomial_same]

/-- The main diagonal of `x₀ x₁` has coefficient `0` at `t ^ 2`. -/
example : PowerSeries.coeff 2 (directionalDiagonalSeries
    (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) fun _ => 1) = 0 := by
  rw [coeff_directionalDiagonalSeries _ _ 2 (Finsupp.single 0 2 + Finsupp.single 1 2)
    (fun i => by fin_cases i <;> simp)]
  rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
    MvPowerSeries.coeff_monomial, ite_eq_right]
  intro h
  have := congrArg (fun f => f 0) h
  simp at this

/-- In the direction `(1/2, 1/2)`, the coefficient at an odd power of `t` is zero: no vector of
natural numbers has coordinates `1/2`. -/
example (H : MvPowerSeries (Fin 2) ℂ) :
    PowerSeries.coeff 1 (directionalDiagonalSeries H fun _ => 1 / 2) = 0 := by
  refine coeff_directionalDiagonalSeries_eq_zero H _ 1 ?_
  rintro ⟨k, hk⟩
  have h := hk 0
  have h2 : ((2 * k 0 : ℕ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * k 0 = 1 := by exact_mod_cast h2
  omega

/-- With no variables, which the wanted declaration excludes by `1 ≤ d`, every coefficient of the
diagonal is the constant coefficient of `H`. -/
example (H : MvPowerSeries (Fin 0) ℂ) (u : Fin 0 → ℝ) (n : ℕ) :
    PowerSeries.coeff n (directionalDiagonalSeries H u) = MvPowerSeries.coeff 0 H :=
  coeff_directionalDiagonalSeries H u n 0 fun i => i.elim0

/-- Over the integers, in one variable and the direction `1`, the diagonal of `x` has
coefficient `1` at `t`. -/
example : PowerSeries.coeff 1
    (directionalDiagonalSeries (MvPowerSeries.X () : MvPowerSeries Unit ℤ) fun _ => 1) = 1 := by
  rw [coeff_directionalDiagonalSeries _ _ 1 (Finsupp.single () 1) (fun _ => by simp),
    MvPowerSeries.X, MvPowerSeries.coeff_monomial_same]

end MathlibExtTest.Combinatorics.Enumerative.DirectionalDiagonal
