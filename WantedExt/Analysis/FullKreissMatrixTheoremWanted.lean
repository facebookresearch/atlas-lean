/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Matrix.KreissMatrixTheorem
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Batteries.Util.ProofWanted

/-!
# The Kreiss matrix theorem

The two-direction Kreiss matrix theorem for square complex matrices in the Euclidean
operator norm: a uniform power bound gives the exterior resolvent estimate, and conversely
an exterior resolvent bound gives a power bound with the dimension-dependent constant
`e * C * min N (n + 1)`. The forward implication, including the pseudospectral disc
bound, is proved in `MathlibExt.Analysis.Matrix.KreissMatrixTheorem`; this file states
the combined theorem. The constants are from L. N. Trefethen, *Finite Difference and
Spectral Methods for Ordinary and Partial Differential Equations*, §4.5, (4.5.6)–(4.5.9).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace MathlibExt.Kreiss

/-- The Kreiss matrix theorem: for a complex `N × N` matrix `A` in the Euclidean operator
norm, a uniform bound `‖A ^ n‖ ≤ C` gives `‖resolvent A z‖ ≤ C / (‖z‖ - 1)` outside the
unit disc, together with the pseudospectral disc bound `‖z‖ ≤ 1 + C * ε` for every
`ε > 0` and every `z ∈ pseudospectrum A ε` (spectral points included by the definition
of `pseudospectrum`); conversely, an exterior resolvent bound gives
`‖A ^ n‖ ≤ e * C * min N (n + 1)`. Membership in the resolvent set rules out using a
totalized inverse at a singular point.

Source: L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and
Partial Differential Equations*, §4.5, (4.5.6)–(4.5.9),
`https://people.maths.ox.ac.uk/trefethen/pdetext.html`. -/
theorem_wanted kreiss_matrix_theorem {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {C : ℝ} :
    ((∀ n : ℕ, ‖A ^ n‖ ≤ C) →
      (∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1))
      ∧ ∀ ε : ℝ, 0 < ε → ∀ z ∈ pseudospectrum A ε, ‖z‖ ≤ 1 + C * ε)
    ∧ ((∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1)) →
      ∀ n : ℕ, ‖A ^ n‖ ≤ Real.exp 1 * C * min (N : ℝ) ((n : ℝ) + 1))

end MathlibExt.Kreiss
