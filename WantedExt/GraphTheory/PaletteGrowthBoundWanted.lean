/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic

namespace MathlibExt.GraphTheory

/-- **Order invariant for a palette stage.** For natural numbers `a`, `s`, `r`, and `n`,
`PaletteGrowthBound a s r n` specifies the proposition defined by
`(r!)^(a*s) ≤ n * s^r * (e^2 * a^2)^(s*r) * (r!)^s`.
Both sides are real numbers, all exponents are natural numbers, and `e = Real.exp 1`.

Source: OpenAI's unrefereed ten-proofs formal development at revision `94bc0feb`,
[`PaletteGrowthBound`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2009-L2013).
-/
public def_wanted PaletteGrowthBound (a s r n : ℕ) :
    {P : Prop // P ↔
      (Nat.factorial r : ℝ) ^ (a * s) ≤
        (n : ℝ) * (s : ℝ) ^ r * ((Real.exp 1) ^ 2 * (a : ℝ) ^ 2) ^ (s * r) *
          (Nat.factorial r : ℝ) ^ s}

end MathlibExt.GraphTheory
