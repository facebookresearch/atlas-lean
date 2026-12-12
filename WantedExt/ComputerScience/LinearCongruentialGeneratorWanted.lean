/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Int.GCD

@[expose] public section

namespace Cslib.Crypto.LinearCongruentialGenerator

/-- **Linear congruential generator.** For positive `q` and `w`, integer coefficients `a, b`,
with `a` coprime to `q`, a seed `s ∈ {0, …, q - 1}` emits `⌊s / w⌋` and updates to
`(a * s + b) mod q`. The output alphabet is exactly `{0, …, ⌊(q - 1) / w⌋}`.
Coprimality for an integer coefficient is expressed using its absolute value.

Integer remainders are nonnegative because `q` is positive, so their conversion to natural
numbers preserves their value.

The hypotheses `_hq`, `_hw` and `_ha` record the source's conditions on the parameters; the
construction does not use them.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, §3.7.1, p. 70; D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical
Algorithms*, third edition, Addison-Wesley, 1997. Boneh and Shoup take `a, b ∈ {0, …, q - 1}`
and `w ≤ q`. -/
def_wanted linearCongruentialGenerator (q w : ℕ) (a b : ℤ)
    (_hq : 1 ≤ q) (_hw : 1 ≤ w) (_ha : Nat.Coprime a.natAbs q) :
    {G : Fin q → Fin ((q - 1) / w + 1) × Fin q //
      ∀ s, (G s).1.val = s.val / w ∧
        (G s).2.val = ((a * (s.val : ℤ) + b) % (q : ℤ)).toNat}

end Cslib.Crypto.LinearCongruentialGenerator

end
