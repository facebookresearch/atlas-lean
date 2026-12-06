/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.Modes

/-!
# Randomized counter mode

The counter is represented by `ZMod (2 ^ b)`, with its least nonnegative representative
encoded as an unsigned binary string of exactly `b` bits, including leading zeros.
A message block is `Fin b → ZMod 2`: `0` and `1` represent the two bits, and coordinate-wise
addition is bitwise XOR. A message is an ordered vector of blocks; the ciphertext pair
represents concatenation of the encoded counter followed by its ordered masked blocks.
-/

@[expose] public section

namespace Cslib.Crypto.Modes

/-- **Randomized counter mode.** For a keyed function `F` on `b`-bit counters with `b`-bit
outputs and a message of `ℓ` blocks, encryption samples a uniform initial counter `x` and
outputs `x ‖ (m₁ ⊕ F(k, x)) ‖ ⋯ ‖ (m_ℓ ⊕ F(k, x + ℓ - 1 mod 2^b))`.
The index `i : Fin ℓ` starts at zero, so block `i` uses `x + i`, with addition modulo `2^b`.
The finite nonempty key space permits the existing scheme's uniform key generation.

This characterizes the encryption law of `ctrScheme`. The construction is defined for every
keyed function; pseudorandomness is assessed separately by `Cslib.Crypto.PRF.prfAdvantage`.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023; M. Bellare, A. Desai, E. Jokipii and P. Rogaway, *A Concrete Security Treatment of
Symmetric Encryption*, Proceedings of the 38th Annual IEEE Symposium on Foundations of
Computer Science (FOCS), 1997. -/
theorem_wanted randomizedCounterMode {K : Type*} [Fintype K] [Nonempty K] (b ℓ : ℕ)
    (F : K → ZMod (2 ^ b) → Fin b → ZMod 2) (k : K) (m : Fin ℓ → Fin b → ZMod 2) :
    (ctrScheme ℓ F).enc k m =
      (Cslib.Probability.PMF.uniformOfFintype (ZMod (2 ^ b))).map fun x =>
        (x, fun i j => m i j + F k (x + (i : ℕ)) j)

end Cslib.Crypto.Modes

end
