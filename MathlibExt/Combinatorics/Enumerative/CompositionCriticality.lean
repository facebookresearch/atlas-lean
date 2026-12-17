/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.OfScalars

/-!
# Criticality of a composition schema

For a power series $g$ with real coefficients and a power series $h$ with nonnegative real
coefficients, `compositionCriticality g h` compares $\tau_h$, the supremum of $h$ on
$[0, \rho_h)$ for the radius of convergence $\rho_h$ of $h$ (its limit there when $\rho_h > 0$,
and $0$ when $\rho_h = 0$), with the radius of convergence $\rho_g$ of $g$: the composition schema
$g(u\,h(z))$ is subcritical, critical or supercritical as $\tau_h$ is less than, equal to or
greater than $\rho_g$.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics*][flajolet2009analytic]
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.CompositionCriticality

open FormalMultilinearSeries
open scoped ENNReal NNReal

/-- **Criticality of a composition schema.**
Let $g(z) = \sum_n g_n z^n$ be a power series with real coefficients and $h(z) = \sum_n h_n z^n$
one with nonnegative real coefficients, with radii of convergence $\rho_g, \rho_h \in [0, \infty]$,
and put
$$\tau_h = \sup_{0 \le x < \rho_h} h(x) \in [0, \infty].$$
When $\rho_h > 0$, this is the limit of $h(x)$ as $x$ increases to $\rho_h$, with $x \to \infty$
when $\rho_h = \infty$, since $h$ is nondecreasing on $[0, \infty)$; when $\rho_h = 0$, it is $0$.
For the bivariate series $F(z, u) = g(u\,h(z))$, the schema is called
subcritical when $\tau_h < \rho_g$, critical when $\tau_h = \rho_g$ and supercritical when
$\tau_h > \rho_g$, the comparisons being in $[0, \infty]$. This definition is the comparison of
$\tau_h$ with $\rho_g$: less for a subcritical schema, equal for a critical one and greater for a
supercritical one.

Source: introduced here, for any power series $g$ with real coefficients and $h$ with nonnegative
coefficients, as the criticality of the composition schema of
[P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.3, (14) and Definition IX.2,
p. 629)][flajolet2009analytic], which is defined there for $g$ and $h$ with nonnegative
coefficients, positive radii of convergence and $h(0) = 0$; §VI.9, pp. 411–412, describes the three
cases for a functional composition. Read in the authors' online edition, PDF dated 26 June 2009. -/
noncomputable def compositionCriticality (g : ℕ → ℝ) (h : ℕ → ℝ≥0) : Ordering :=
  compare
    (⨆ x : ℝ≥0∞, ⨆ _ : x < (ofScalars ℝ fun n ↦ (h n : ℝ)).radius, ∑' n, (h n : ℝ≥0∞) * x ^ n)
    (ofScalars ℝ g).radius

end MathlibExt.Combinatorics.Enumerative.CompositionCriticality
