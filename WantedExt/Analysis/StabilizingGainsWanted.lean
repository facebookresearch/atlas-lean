/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Wanted: stabilizing proportional and PI gains for first- and second-order plants

For the first-order plant `P(s) = b / (s + a)` with `b > 0` and `k_i ≠ 0` under PI control
`C(s) = k_p + k_i / s`, the closed-loop characteristic polynomial is
`a_cl(s) = s^2 + (a + b k_p) s + b k_i`, Hurwitz exactly when `a + b k_p > 0` and `k_i > 0`;
for the integrating plant `P(s) = b / (s (s + a))` with `a > 0`, `b > 0` and `k ≠ 0` under
proportional control `C = k`, it is `a_cl(s) = s^2 + a s + b k`, Hurwitz exactly when
`k > 0`. For the same `a,b > 0`, as `k` varies over `(0, ∞)`, the roots of the cleared
polynomial are `s_±(k) = (-a ± √(a^2 - 4 b k)) / 2`: real and distinct below `a^2 / (4 b)`,
both branches equal `-a / 2` at `a^2 / (4 b)`, and a complex pair with real part `-a / 2`
above it.

Source: K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists
and Engineers*, 2nd ed., Princeton University Press, 2021, Sections 2.2-2.3: the PI
closed-loop polynomial (2.26) on p. 2-15 and the second-order Routh-Hurwitz conditions on
p. 2-10 (http://fbsbook.org). The page's general remarks on well-posedness, the degree of
`a_cl`, and the singular example are background; the statement below covers the three
numbered claims. Hurwitzness is `Polynomial.IsHurwitz` from
`MathlibExt.Algebra.Polynomial.RouthHurwitzCubic`.
-/

open Polynomial

@[expose] public section

namespace MathlibExt.Analysis.StabilizingGainsWanted

/-- Root `s₊(k) = (-a + √(a^2 - 4 * b * k)) / 2` of the cleared polynomial
`s^2 + a s + b k`, with the complex square root, so the formula is valid in every regime. -/
noncomputable def polePlus (a b k : ℝ) : ℂ :=
  (-(a : ℂ) + Complex.sqrt ((a ^ 2 - 4 * b * k : ℝ) : ℂ)) / 2

/-- Root `s₋(k) = (-a - √(a^2 - 4 * b * k)) / 2` of the cleared polynomial
`s^2 + a s + b k`, with the complex square root, so the formula is valid in every regime. -/
noncomputable def poleMinus (a b k : ℝ) : ℂ :=
  (-(a : ℂ) - Complex.sqrt ((a ^ 2 - 4 * b * k : ℝ) : ℂ)) / 2

/-- **Stabilizing proportional and PI gains for first- and second-order plants**
(K. J. Åström and R. M. Murray, *Feedback Systems*, 2nd ed., Princeton University Press,
2021, Sections 2.2-2.3). (1) For `P(s) = b / (s + a)` with `b > 0` under
`C(s) = k_p + k_i / s` with `k_i ≠ 0`, clearing denominators gives
`s (s + a) + b (k_p s + k_i) = s^2 + (a + b k_p) s + b k_i`, which is Hurwitz
(all complex roots in the open left half-plane) iff `a + b k_p > 0` and `k_i > 0`.
(2) For `P(s) = b / (s (s + a))` with `a, b > 0` under `C = k` with `k ≠ 0`,
`s (s + a) + b k = s^2 + a s + b k`, which is Hurwitz iff `k > 0`.
(3) For the same `a, b > 0` and `0 < k`, the roots of `s^2 + a s + b k` are exactly
`s_±(k)`, which are real and distinct for `k < a^2 / (4 b)`, both branches equal
`-a / 2` for `k = a^2 / (4 b)`, and nonreal with real part `-a / 2` for
`k > a^2 / (4 b)`. -/
theorem_wanted stabilizing_proportional_pi_gains (a b kp ki k : ℝ) :
    (0 < b → ki ≠ 0 →
      (X * (X + C a) + C b * (C kp * X + C ki)
        = X ^ 2 + C (a + b * kp) * X + C (b * ki))
      ∧ ((X ^ 2 + C (a + b * kp) * X + C (b * ki)).IsHurwitz ↔
        0 < a + b * kp ∧ 0 < ki))
    ∧ (0 < a → 0 < b → k ≠ 0 →
      (X * (X + C a) + C (b * k) = X ^ 2 + C a * X + C (b * k))
      ∧ ((X ^ 2 + C a * X + C (b * k)).IsHurwitz ↔ 0 < k))
    ∧ (0 < a → 0 < b → 0 < k →
      (∀ z : ℂ, aeval z (X ^ 2 + C a * X + C (b * k)) = 0 ↔
        (z = polePlus a b k ∨ z = poleMinus a b k))
      ∧ (k < a ^ 2 / (4 * b) →
        (polePlus a b k).im = 0 ∧ (poleMinus a b k).im = 0 ∧
        polePlus a b k ≠ poleMinus a b k)
      ∧ (k = a ^ 2 / (4 * b) →
        polePlus a b k = ↑(-a / 2) ∧ poleMinus a b k = ↑(-a / 2))
      ∧ (a ^ 2 / (4 * b) < k →
        (polePlus a b k).re = -a / 2 ∧ (poleMinus a b k).re = -a / 2 ∧
        (polePlus a b k).im ≠ 0 ∧ (poleMinus a b k).im ≠ 0))

end MathlibExt.Analysis.StabilizingGainsWanted
