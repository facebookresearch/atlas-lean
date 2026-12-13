/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fibres of the complex exponential (wanted)

For `r > 0` and `θ ∈ ℝ`, the equation `exp (u + v * I) = r * exp (θ * I)` with
`u, v ∈ ℝ` holds exactly when `u = log r` and `v = θ + k * (2 * π)` for some
integer `k`.
-/

@[expose] public section

namespace WantedExt.Analysis.ComplexExpFiberWanted

/-- **Fibres of the complex exponential.** Fix `r > 0` and `θ ∈ ℝ`. For `u, v ∈ ℝ`,
`Complex.exp (u + v * Complex.I) = r * Complex.exp (θ * Complex.I)` holds if and only if
`u = Real.log r` and `v = θ + k * (2 * Real.pi)` for some integer `k`.

Sources: M. Beck, G. Marchesi, D. Pixton and L. Sabalka, _A First Course in Complex
Analysis_, edition 1.6 (August 2025), §3.5, between Definitions 3.5.1 and 3.5.2, p. 51;
J. Lebl, _Guide to Cultivating Complex Analysis_, version 1.10,
https://www.jirka.org/ca/ca.pdf, §4.1.1, pp. 91–92, for the multivalued logarithm;
§1.2.3, p. 16, for the full set of arguments, and §1.2.4, equation (1.2), p. 17, for the
periodicity. -/
public theorem_wanted complex_exp_fiber (r θ u v : ℝ) (hr : 0 < r) :
    Complex.exp (↑u + ↑v * Complex.I) = ↑r * Complex.exp (↑θ * Complex.I) ↔
      u = Real.log r ∧ ∃ k : ℤ, v = θ + ↑k * (2 * Real.pi)

end WantedExt.Analysis.ComplexExpFiberWanted
