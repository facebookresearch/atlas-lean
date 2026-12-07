/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Rat

@[expose] public section

namespace MathlibExt.Logic.PoonenExplicitFormulaWanted

/-- Poonen's explicit `∀²∃⁷` definition of `ℤ` in `ℚ`: a rational `t` is an integer exactly
when, for every rational `a, b`, the displayed polynomial with integer coefficients has a
rational zero in `x₁, x₂, x₃, x₄, y₂, y₃, y₄`.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, Theorem 4.1 and its proof, p. 4 of the author's
version corrected April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>). -/
public theorem_wanted mem_range_intCast_iff_forall_exists_poonen (t : ℚ) :
    t ∈ Set.range ((↑) : ℤ → ℚ) ↔
      ∀ a b : ℚ, ∃ x₁ x₂ x₃ x₄ y₂ y₃ y₄ : ℚ,
        (a + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) *
          (b + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) *
          ((x₁ ^ 2 - a * x₂ ^ 2 - b * x₃ ^ 2 + a * b * x₄ ^ 2 - 1) ^ 2 +
            ∏ n ∈ Finset.range 2310,
              (((n : ℚ) - t - 2 * x₁) ^ 2 - 4 * a * y₂ ^ 2 - 4 * b * y₃ ^ 2 +
                4 * a * b * y₄ ^ 2 - 4) ^ 2) = 0

end MathlibExt.Logic.PoonenExplicitFormulaWanted
