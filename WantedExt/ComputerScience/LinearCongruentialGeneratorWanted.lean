/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Int.GCD

@[expose] public section

namespace Cslib.Crypto.LinearCongruentialGenerator

/-- Emit from the current state at each step and return the state after `n` updates. -/
def multiOutput (q w n : ℕ)
    (G : Fin q → Fin ((q - 1) / w + 1) × Fin q) (s : Fin q) :
    (Fin n → Fin ((q - 1) / w + 1)) × Fin q :=
  (fun i => (G ((fun t => (G t).2)^[i.val] s)).1,
    (fun t => (G t).2)^[n] s)

/-- **Linear congruential generator.** For positive `q` and `w`, integer coefficients `a, b`,
with `a` coprime to `q`, a seed `s ∈ {0, …, q - 1}` emits `⌊s / w⌋` and updates to
`(a * s + b) mod q`. The output alphabet is exactly `{0, …, ⌊(q - 1) / w⌋}`.
Coprimality for an integer coefficient is expressed using its absolute value.

The multi-output refinement emits `⌊sᵢ / w⌋` before each update, starting with `s₀ = s`;
`multiOutput` also returns the final state. Integer remainders are nonnegative because `q`
is positive, so their conversion to natural numbers preserves their value.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023; D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*,
third edition, Addison-Wesley, 1997. -/
def_wanted linearCongruentialGenerator (q w : ℕ) (a b : ℤ)
    (hq : 1 ≤ q) (hw : 1 ≤ w) (ha : Nat.Coprime a.natAbs q) :
    {G : Fin q → Fin ((q - 1) / w + 1) × Fin q //
      (∀ s, (G s).1.val = s.val / w ∧
        (G s).2.val = ((a * (s.val : ℤ) + b) % (q : ℤ)).toNat) ∧
      (∀ (n : ℕ) (s : Fin q) (i : Fin n),
        ((multiOutput q w n G s).1 i).val =
          ((fun t => (G t).2)^[i.val] s).val / w)}

end Cslib.Crypto.LinearCongruentialGenerator

end
