/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Real.Basic

/-!
# The combination index of a two-drug combination

The combination index of doses `x₀, x₁` at an effect `y`, relative to the single-agent doses
`X₀(y), X₁(y)` with that effect: Loewe additivity holds at `y` when it equals one.

## References

* B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in complex
  dose-response landscapes using an interaction potency model", Computational and Structural
  Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (2)–(3).
-/

@[expose] public section

namespace MathlibExt.Biology.Biophysics.CombinationIndex

/-- The combination index $x_0 / X_0(y) + x_1 / X_1(y)$ of doses $x$ at effect $y$, for single-agent
inverse doses $X_j(y)$, with the convention $x / 0 = 0$.

Source: B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in complex
dose-response landscapes using an interaction potency model", Computational and Structural
Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (2)–(3). -/
noncomputable def combinationIndex (X : Fin 2 → ℝ → ℝ) (x : Fin 2 → ℝ) (y : ℝ) : ℝ :=
  x 0 / X 0 y + x 1 / X 1 y

end MathlibExt.Biology.Biophysics.CombinationIndex
