/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.NumberTheory.ShoupMultiplication

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.ShoupMultiplication

/-- **Harvey's lazy butterfly on redundant residues.** For a word base `β ≥ 2`, a modulus
`1 < p` with `4 * p < β`, a fixed factor `0 < W < p`, and `W' = ⌊W * β / p⌋`, inputs
`X, Y ∈ [0, 2 * p)` produce representatives of `X + Y` and `W * (X - Y)` in the same
redundant range. The sum is corrected once by `2 * p`; the difference uses the original `X`.
Shoup multiplication uses `Q = ⌊W' * T / β⌋` and the low words of `W * T` and `Q * p`.
The remainder candidate already lies in `[0, 2 * p)`, so the final subtraction of `p` is omitted.

The word parameters are natural numbers; signed subtraction and remainders are in `ℤ`.
The bound `4 * p < β` expresses the strict inequality `p < β / 4` without truncated division.
Both additions fit in a word, the subtraction forming `T` is exact, all stored registers
lie in `[0, β)`, and the three products fit in two words. The quotient is the high word of
`W' * T`, while the output is recovered from the low words of the other two products.
The underlying multiplication result is `quotient_estimate`.

In the number-theoretic transform setting, `p` is prime with `p ≡ 1 (mod L)` and `W` is a
power of a primitive `L`-th root of unity. This is the decimation-in-frequency butterfly;
one final pass of conditional subtraction of `p` normalizes the outputs to `[0, p)`.

Source: David Harvey, *Faster arithmetic for number-theoretic transforms*, Journal of
Symbolic Computation 60 (2014), 113–119, DOI: 10.1016/j.jsc.2013.09.002,
arXiv:1205.2926v2, §1 (Algorithm 1) and §3 (Algorithm 3 and Theorem 2). -/
public theorem_wanted lazy_butterfly {β p W W' X Y X' T Q : ℕ} {Y' : ℤ}
    (hβ : 2 ≤ β) (hp : 1 < p) (hpβ : 4 * p < β) (hW₀ : 0 < W) (hWp : W < p)
    (hW' : W' = W * β / p) (hX : X < 2 * p) (hY : Y < 2 * p)
    (hX' : X' = if 2 * p ≤ X + Y then X + Y - 2 * p else X + Y)
    (hT : T = X + 2 * p - Y) (hQ : Q = W' * T / β)
    (hY' : Y' = ((W : ℤ) * T - Q * p) % β) :
    (X' : ℤ) ≡ (X : ℤ) + Y [ZMOD p] ∧
      Y' ≡ (W : ℤ) * ((X : ℤ) - Y) [ZMOD p] ∧
      0 ≤ X' ∧ X' < 2 * p ∧ 0 ≤ Y' ∧ Y' < 2 * p ∧
      X + Y < β ∧ X + 2 * p < β ∧ Y ≤ X + 2 * p ∧
      (T : ℤ) = (X : ℤ) + 2 * p - Y ∧
      X' < β ∧ T < β ∧ Q < β ∧ Y' < β ∧
      0 < W' ∧ W' < β ∧
      W' * T < β * β ∧ W * T < β * β ∧ Q * p < β * β ∧
      W' * T = Q * β + W' * T % β ∧
      Y' = ((W : ℤ) * T % β - (Q : ℤ) * p % β) % β ∧
      Y' = (W : ℤ) * T - Q * p

end Cslib.Algorithms.Lean.ShoupMultiplication
