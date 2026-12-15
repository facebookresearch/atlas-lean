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

* `directionalDiagonal`: the directional diagonal, with its coefficient formula.

## Implementation notes

The coefficient at `n` is the coefficient of `H` at an exponent vector `k` with `kᵢ = n uᵢ` for
every `i`, chosen when one exists, and zero otherwise. Such a `k` is unique, since its coordinates
are the real numbers `n uᵢ`, so the formula holds at every such `k`.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§2.1, p. 33, and Definition 2.28, pp. 61–62)][pemantle2024analytic]
-/

@[expose] public section

namespace MathlibExt.Combinatorics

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
public noncomputable def directionalDiagonal (d : ℕ) (hd : 1 ≤ d)
    (H : MvPowerSeries (Fin d) ℂ) (u : Fin d → ℝ) :
    {D : PowerSeries ℂ // ∀ n : ℕ,
      (∀ k : Fin d →₀ ℕ,
        (∀ i : Fin d, (k i : ℝ) = (n : ℝ) * u i) →
          PowerSeries.coeff n D = MvPowerSeries.coeff k H) ∧
      ((¬ ∃ k : Fin d →₀ ℕ, ∀ i : Fin d, (k i : ℝ) = (n : ℝ) * u i) →
        PowerSeries.coeff n D = 0)} :=
  have _ := hd
  ⟨PowerSeries.mk fun n => by
      classical
      exact if h : ∃ k : Fin d →₀ ℕ, ∀ i : Fin d, (k i : ℝ) = (n : ℝ) * u i then
        MvPowerSeries.coeff h.choose H else 0,
    fun n => by
      classical
      refine ⟨fun k hk => ?_, fun hno => ?_⟩
      · have h : ∃ k : Fin d →₀ ℕ, ∀ i : Fin d, (k i : ℝ) = (n : ℝ) * u i := ⟨k, hk⟩
        rw [PowerSeries.coeff_mk, dite_eq_left h, show h.choose = k from Finsupp.ext fun i => by
          exact_mod_cast (h.choose_spec i).trans (hk i).symm]
      · rw [PowerSeries.coeff_mk, dite_eq_right hno]⟩

end MathlibExt.Combinatorics
