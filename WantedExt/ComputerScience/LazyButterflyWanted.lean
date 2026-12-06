/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.NumberTheory.ShoupMultiplication

namespace Cslib.Algorithms.Lean.LazyButterfly

/-- **Lazy decimation-in-time butterfly on redundant residues.** Let `β ≥ 2`, `1 < p`,
`4 * p < β` (equivalently, `p < β / 4` over the rationals), and `0 < W < p`. Precompute
`W' = ⌊W * β / p⌋`. For original inputs `X₀, Y ∈ [0, 4 * p)`, subtract `2 * p` from `X₀`
once if needed, obtaining `X`. Take `Q = ⌊W' * Y / β⌋` and `T = (W * Y - Q * p) mod β`,
then return `X' = X + T` and `Y' = X + 2 * p - T`.

The outputs represent `X₀ + W * Y` and `X₀ - W * Y` modulo `p` and lie in `[0, 4 * p)`.
The corrected input and `T` lie in `[0, 2 * p)`. All single-word register values, including
the low words of `W * Y` and `Q * p` and the intermediate `X + 2 * p`, lie in `[0, β)`.
The products `W' * Y`, `W * Y`, and `Q * p` fit in two words; `Q` is the high word of the
first, and `T` is recovered from the low words of the other two without a modular correction.
The multiplication step uses `ShoupMultiplication.quotient_estimate` with input `Y`.

Word inputs and quotients are natural numbers; subtraction and remainders are in `ℤ`.
Primality and root-of-unity assumptions describe the transform setting, not this arithmetic
identity.

Source: David Harvey, *Faster arithmetic for number-theoretic transforms*, Journal of Symbolic
Computation 60 (2014), 113–119, DOI: 10.1016/j.jsc.2013.09.002; arXiv:1205.2926v2,
§1 (setting), §4, Algorithm 4 and Theorem 3. -/
public theorem_wanted correctness {β p W W' X₀ Y Q : ℕ} {X T X' Y' : ℤ}
    (hβ : 2 ≤ β) (hp : 1 < p) (hpβ : 4 * p < β)
    (hW₀ : 0 < W) (hWp : W < p) (hW' : W' = W * β / p)
    (hX₀ : X₀ < 4 * p) (hY : Y < 4 * p)
    (hX : X = if (2 * p : ℤ) ≤ X₀ then (X₀ : ℤ) - 2 * p else X₀)
    (hQ : Q = W' * Y / β) (hT : T = (W * Y - Q * p : ℤ) % β)
    (hX' : X' = X + T) (hY' : Y' = X + 2 * p - T) :
    X' ≡ (X₀ : ℤ) + W * Y [ZMOD p] ∧
      Y' ≡ (X₀ : ℤ) - W * Y [ZMOD p] ∧
      0 ≤ X ∧ X < 2 * p ∧ 0 ≤ T ∧ T < 2 * p ∧
      0 ≤ X' ∧ X' < 4 * p ∧ 0 ≤ Y' ∧ Y' < 4 * p ∧
      0 < W' ∧ W' < β ∧ Q < β ∧
      T = (W * Y - Q * p : ℤ) ∧
      T = ((W * Y : ℤ) % β - (Q * p : ℤ) % β) % β ∧
      W' * Y < β * β ∧ W * Y < β * β ∧ Q * p < β * β ∧
      ∀ R : ℤ,
        R ∈ [(p : ℤ), W, W', X₀, Y, 2 * p, X, Q,
          (W * Y : ℤ) % β, (Q * p : ℤ) % β, T, X + 2 * p, X', Y'] →
        0 ≤ R ∧ R < β

end Cslib.Algorithms.Lean.LazyButterfly
