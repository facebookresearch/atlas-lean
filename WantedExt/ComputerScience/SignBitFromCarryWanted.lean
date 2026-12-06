/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PPML.DReLUFromMSB

namespace Cslib.Crypto.PPML.DReLUFromMSB

/-- **Sign bit of an additively shared ring element from a carry.** For `ℓ ≥ 2`,
natural representatives of additive shares modulo `2 ^ ℓ` decompose into Boolean
top bits and bounded low parts. The sign bit is their top-bit XOR with the strict
low-part carry, obtained by one comparison of two `ℓ - 1`-bit inputs. DReLU is
the complement of the sign bit and is true exactly for nonnegative two's-complement
values, including zero. Every Boolean sharing of that comparison reconstructs
DReLU from the local outputs `msb ℓ a_b ^^ c_b ^^ b`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020,
DOI 10.1145/3372297.3417274; [arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1),
rendered p. 6, §3.2 and Algorithm 2. -/
public theorem_wanted signBit_from_carry (ℓ a a₀ a₁ : ℕ) (hℓ : 2 ≤ ℓ)
    (ha : a ≡ a₀ + a₁ [MOD 2 ^ ℓ]) :
    (a₀ % 2 ^ ℓ = (if msb ℓ a₀ then 2 ^ (ℓ - 1) else 0) + lowBits ℓ a₀) ∧
    (a₁ % 2 ^ ℓ = (if msb ℓ a₁ then 2 ^ (ℓ - 1) else 0) + lowBits ℓ a₁) ∧
    lowBits ℓ a₀ < 2 ^ (ℓ - 1) ∧
    lowBits ℓ a₁ < 2 ^ (ℓ - 1) ∧
    (lowCarry ℓ a₀ a₁ = decide (2 ^ (ℓ - 1) - 1 < lowBits ℓ a₀ + lowBits ℓ a₁)) ∧
    (lowCarry ℓ a₀ a₁ = decide (2 ^ (ℓ - 1) - 1 - lowBits ℓ a₀ < lowBits ℓ a₁)) ∧
    (2 ^ (ℓ - 1) - 1 - lowBits ℓ a₀ < 2 ^ (ℓ - 1) ∧
      lowBits ℓ a₁ < 2 ^ (ℓ - 1)) ∧
    (msb ℓ a = (msb ℓ a₀ ^^ msb ℓ a₁ ^^ lowCarry ℓ a₀ a₁)) ∧
    (drelu ℓ a = true ↔ 0 ≤ toSigned ℓ a) ∧
    (drelu ℓ a = (true ^^ msb ℓ a)) ∧
    drelu ℓ 0 = true ∧
    (drelu ℓ a = (true ^^ (msb ℓ a₀ ^^ msb ℓ a₁ ^^ lowCarry ℓ a₀ a₁))) ∧
    (∀ c₀ c₁ : Bool,
      (c₀ ^^ c₁) = decide (2 ^ (ℓ - 1) - 1 - lowBits ℓ a₀ < lowBits ℓ a₁) →
      ((msb ℓ a₀ ^^ c₀ ^^ false) ^^ (msb ℓ a₁ ^^ c₁ ^^ true)) = drelu ℓ a)

end Cslib.Crypto.PPML.DReLUFromMSB
