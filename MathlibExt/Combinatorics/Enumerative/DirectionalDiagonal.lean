/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Directional diagonals of formal power series

The directional diagonal of a multivariate formal power series `H` in a direction `u ∈ ℝᵈ` is the
univariate series whose coefficient at `n` is the coefficient of `H` at the exponent vector `n u`,
and zero when `n u` is not a vector of natural numbers.

## Main definitions

* `directionalDiagonalSeries`: the directional diagonal of a power series over any semiring, in
  any set of variables.
* `directionalDiagonal`: the directional diagonal of a complex power series in `d ≥ 1` variables,
  with its coefficient formula.

## Main statements

* `coeff_directionalDiagonalSeries`: the coefficient at `n` is the coefficient of `H` at any
  exponent vector `k` with `kᵢ = n uᵢ` for every `i`.
* `coeff_directionalDiagonalSeries_eq_zero`: the coefficient at `n` is zero when there is no such
  exponent vector.

## Implementation notes

The coefficient at `n` is the coefficient of `H` at an exponent vector `k` with `kᵢ = n uᵢ` for
every `i`, chosen when one exists, and zero otherwise. Such a `k` is unique, since its coordinates
are the real numbers `n uᵢ`, so the formula holds at every such `k`. The construction needs neither
complex coefficients nor finitely many variables nor `d ≥ 1`, so `directionalDiagonal` is
`directionalDiagonalSeries` paired with its two coefficient lemmas.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§2.1, p. 33, and Definition 2.28, pp. 61–62)][pemantle2024acsv]
-/

@[expose] public section

namespace MathlibExt.Combinatorics

/-- **Directional diagonal of a power series over a semiring.** For a power series $H$ over a
semiring $R$ in variables indexed by a set $\sigma$, and a direction $u \in \mathbb{R}^\sigma$, this
is the univariate power series whose coefficient at $n$ is the coefficient of $H$ at the exponent
vector $k$, a finitely supported function from $\sigma$ to $\mathbb{N}$, with $k_i = n u_i$ for
every $i \in \sigma$, and $0$ when no such exponent vector exists.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Definition 2.28, pp. 61–62)][pemantle2024acsv], for complex power series in $d$ variables; the
construction is the same for any semiring and any set of variables. -/
public noncomputable def directionalDiagonalSeries {σ R : Type*} [Semiring R]
    (H : MvPowerSeries σ R) (u : σ → ℝ) : PowerSeries R :=
  PowerSeries.mk fun n => by
    classical
    exact if h : ∃ k : σ →₀ ℕ, ∀ i : σ, (k i : ℝ) = (n : ℝ) * u i then
      MvPowerSeries.coeff h.choose H else 0

/-- **Coefficients of a directional diagonal.** For a power series $H$ over a semiring in
variables indexed by a set $\sigma$, a direction $u \in \mathbb{R}^\sigma$ and $n \in \mathbb{N}$,
if $k$ is a finitely supported exponent vector with $k_i = n u_i$ for every $i \in \sigma$, then
the coefficient of the directional diagonal at $n$ is the coefficient of $H$ at $k$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Definition 2.28, pp. 61–62)][pemantle2024acsv], for complex power series in $d$ variables. -/
public theorem coeff_directionalDiagonalSeries {σ R : Type*} [Semiring R]
    (H : MvPowerSeries σ R) (u : σ → ℝ) (n : ℕ) (k : σ →₀ ℕ)
    (hk : ∀ i : σ, (k i : ℝ) = (n : ℝ) * u i) :
    PowerSeries.coeff n (directionalDiagonalSeries H u) = MvPowerSeries.coeff k H := by
  classical
  have h : ∃ k : σ →₀ ℕ, ∀ i : σ, (k i : ℝ) = (n : ℝ) * u i := ⟨k, hk⟩
  rw [directionalDiagonalSeries, PowerSeries.coeff_mk, dite_eq_left h,
    show h.choose = k from Finsupp.ext fun i => by
      exact_mod_cast (h.choose_spec i).trans (hk i).symm]

/-- **Vanishing coefficients of a directional diagonal.** For a power series $H$ over a
semiring in variables indexed by a set $\sigma$, a direction $u \in \mathbb{R}^\sigma$ and
$n \in \mathbb{N}$, if no finitely supported exponent vector $k$ has $k_i = n u_i$ for every
$i \in \sigma$, then the coefficient of the directional diagonal at $n$ is $0$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Definition 2.28, pp. 61–62)][pemantle2024acsv], for complex power series in $d$ variables. -/
public theorem coeff_directionalDiagonalSeries_eq_zero {σ R : Type*} [Semiring R]
    (H : MvPowerSeries σ R) (u : σ → ℝ) (n : ℕ)
    (h : ¬ ∃ k : σ →₀ ℕ, ∀ i : σ, (k i : ℝ) = (n : ℝ) * u i) :
    PowerSeries.coeff n (directionalDiagonalSeries H u) = 0 := by
  classical
  rw [directionalDiagonalSeries, PowerSeries.coeff_mk, dite_eq_right h]

-- `hd` is unused: the construction is `directionalDiagonalSeries`, with the coefficient formula
-- from `coeff_directionalDiagonalSeries` and `coeff_directionalDiagonalSeries_eq_zero`, none of
-- which needs `d ≥ 1`.
set_option linter.unusedVariables false in
/-- **Directional diagonal of a formal power series.** For `d ≥ 1`, a formal power series
`H ∈ ℂ[[x₁, …, x_d]]`, and a direction `u ∈ ℝᵈ`, the directional diagonal is the univariate
formal power series `D(t) = ∑_{n ≥ 0} h_{n u} t^n`. Its coefficient at `n` equals the
coefficient of `H` at a natural exponent vector `k` whenever `kᵢ = n uᵢ` for every coordinate;
it is zero if no such natural exponent vector exists. For the all-ones direction, this
formula reads `[t^n] D = h_{(n, …, n)}`, the main (complete) diagonal.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, §2.1, p. 33,
Definition 2.28 and the observation following it, pp. 61–62:
https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=61. -/
@[nolint unusedArguments]
public noncomputable def directionalDiagonal (d : ℕ) (hd : 1 ≤ d)
    (H : MvPowerSeries (Fin d) ℂ) (u : Fin d → ℝ) :
    {D : PowerSeries ℂ // ∀ n : ℕ,
      (∀ k : Fin d →₀ ℕ,
        (∀ i : Fin d, (k i : ℝ) = (n : ℝ) * u i) →
          PowerSeries.coeff n D = MvPowerSeries.coeff k H) ∧
      ((¬ ∃ k : Fin d →₀ ℕ, ∀ i : Fin d, (k i : ℝ) = (n : ℝ) * u i) →
        PowerSeries.coeff n D = 0)} :=
  ⟨directionalDiagonalSeries H u, fun n =>
    ⟨coeff_directionalDiagonalSeries H u n, coeff_directionalDiagonalSeries_eq_zero H u n⟩⟩

end MathlibExt.Combinatorics
