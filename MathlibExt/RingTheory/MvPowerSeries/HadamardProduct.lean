/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The Hadamard product of multivariate formal power series

The Hadamard product multiplies the coefficients of formal power series $F$ and $G$, in any
family of variables with coefficients in a semiring, exponent vector by exponent vector.

## Main definitions

* `MvPowerSeries.mvHadamardProduct`: the series $F \odot G$ with the coefficientwise products as
  coefficients, and its coefficient formula `MvPowerSeries.coeff_mvHadamardProduct`.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§2.4.1, Example 2.31, p. 63)][pemantle2024acsv], for complex series in $d$ variables
-/

@[expose] public section

namespace MvPowerSeries

/-- **Hadamard product of multivariate formal power series over a semiring.** Let $R$ be a
semiring and let $\sigma$ be any index set, possibly empty or infinite, for the variables $z_i$,
$i \in \sigma$. An exponent vector is a finitely supported function $r : \sigma \to \mathbb{N}$,
and $z^r = \prod_{i \in \sigma} z_i^{r_i}$. For formal power series $F = \sum_r a_r z^r$ and
$G = \sum_r b_r z^r$ in these variables with coefficients $a_r, b_r \in R$, their Hadamard product
$F \odot G = \sum_r a_r b_r z^r$ has coefficient $a_r b_r$ at each exponent vector $r$, the
coefficient of $F$ written on the left.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.4.1, Example 2.31, p. 63)][pemantle2024acsv], stated there for complex series in $d$
variables. -/
noncomputable def mvHadamardProduct {σ R : Type*} [Semiring R] (F G : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun r => coeff r F * coeff r G

-- The coefficient of the Hadamard product at an exponent vector is the product of the
-- coefficients of the two series there.
@[simp]
theorem coeff_mvHadamardProduct {σ R : Type*} [Semiring R] (F G : MvPowerSeries σ R)
    (r : σ →₀ ℕ) :
    coeff r (mvHadamardProduct F G) = coeff r F * coeff r G :=
  rfl

end MvPowerSeries
