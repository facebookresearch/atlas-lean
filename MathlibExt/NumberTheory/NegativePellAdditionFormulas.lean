/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralPellBisectors
import Mathlib.Tactic.LinearCombination

/-!
# Addition and doubling formulas for the negative Pell sequences

Let `d` be a natural number such that `x² - d y² = -1` has an integral solution, and let `n ≤ m`
be natural indices. The coordinate addition identity gives the formulas at `m + n` and, with equal
summands, at `2 * n`. For subtraction, expand the coordinates at `m = (m - n) + n` and multiply by
the conjugate of the power at `n`; the signed norm is its own inverse. The argument needs neither
`d > 1` nor square-freeness.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, pp. 1–26, Proposition 6(a)–(b),
  equations (27)–(32), p. 19.
- Thomas Koshy, *Pell and Pell–Lucas Numbers with Applications*, Springer, 2014, §2.4,
  cited by Hirotsu for the negative Pell sequences in Proposition 5.
- Paulo Ribenboim, *The New Book of Prime Number Records*, Springer, 1996, Chapter 2, IV,
  cited by Hirotsu for the corresponding Lucas sequence identities.
- The conjugate and signed norm calculation also appears in `negPell_sum_difference_formulas`
  in `MathlibExt.NumberTheory.NegativePellSequences`.
-/

namespace MetaMathlibExt

/-- **Addition and doubling formulas for the negative Pell sequences.** Let $d$ be a natural
number such that $x^2 - dy^2 = -1$ has an integral solution, let $(X, Y)$ be the solution of
$x^2 - dy^2 = -1$ in natural numbers with the least positive $Y$, and let $f_n$ and $g_n$ be the
integers defined by $f_0 = 1$, $g_0 = 0$, $f_{n+1} = X f_n + dY g_n$ and
$g_{n+1} = Y f_n + X g_n$, so that $(X + Y\sqrt d)^n = f_n + g_n \sqrt d$. Then for all natural
numbers $n \le m$,
$$
\begin{aligned}
f_{m+n} &= f_m f_n + d g_m g_n, & g_{m+n} &= f_m g_n + g_m f_n, \\
f_{m-n} &= (-1)^n (f_m f_n - d g_m g_n), & g_{m-n} &= (-1)^{n+1} (f_m g_n - g_m f_n), \\
f_{2n} &= f_n^2 + d g_n^2, & g_{2n} &= 2 f_n g_n.
\end{aligned}
$$

The paper also assumes $d > 1$; this is not needed.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Proposition 6 (`integers-2024-A111-prop-6`). -/
public theorem negPell_addition_formulas (d : ℕ) (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (m n : ℕ) (hnm : n ≤ m) :
    negPellF d (m + n) = negPellF d m * negPellF d n + d * negPellG d m * negPellG d n ∧
      negPellG d (m + n) = negPellF d m * negPellG d n + negPellG d m * negPellF d n ∧
      negPellF d (m - n) =
        (-1) ^ n * (negPellF d m * negPellF d n - d * negPellG d m * negPellG d n) ∧
      negPellG d (m - n) =
        (-1) ^ (n + 1) * (negPellF d m * negPellG d n - negPellG d m * negPellF d n) ∧
      negPellF d (2 * n) = negPellF d n ^ 2 + d * negPellG d n ^ 2 ∧
      negPellG d (2 * n) = 2 * negPellF d n * negPellG d n := by
  obtain ⟨haddF, haddG⟩ := negPell_add d m n
  obtain ⟨hdoubleF, hdoubleG⟩ := negPell_add d n n
  obtain ⟨hFm, hGm⟩ := negPell_add d (m - n) n
  rw [Nat.sub_add_cancel hnm] at hFm hGm
  have hnorm : (-1 : ℤ) ^ n * (negPellF d n ^ 2 - d * negPellG d n ^ 2) = 1 := by
    rw [negPell_norm_of_solvable d hneg n, ← mul_pow]
    norm_num
  rw [two_mul]
  refine ⟨haddF, haddG, ?_, ?_, ?_, ?_⟩
  · rw [hFm, hGm]
    linear_combination -negPellF d (m - n) * hnorm
  · rw [hFm, hGm, pow_succ (-1 : ℤ) n]
    linear_combination -negPellG d (m - n) * hnorm
  · rw [hdoubleF]
    ring
  · rw [hdoubleG]
    ring

end MetaMathlibExt
