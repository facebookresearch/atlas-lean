/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.RSA
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.Computable

namespace Cslib.Crypto.PublicKey.RSA.Key

/-- **Factoring RSA moduli that share a prime.** The gcd of two natural numbers is computable
in polynomial time in the length of their binary encodings. The input encoding tags the bits
of each component using Mathlib's product encoding; the output uses its binary natural-number
encoding. If two RSA moduli are `p * q₁` and `p * q₂`, where `p`, `q₁` and `q₂` are prime and
`q₁ ≠ q₂`, their gcd is `p`, and division by it recovers `q₁` and `q₂`. The existing RSA key
model requires distinct prime factors within each key. Consequently pairwise gcds factor keys
whose low-entropy generation repeats a prime with distinct remaining prime factors.

Source: N. Heninger, Z. Durumeric, E. Wustrow and J. A. Halderman,
"Mining Your Ps and Qs: Detection of Widespread Weak Keys in Network Devices",
Proceedings of the 21st USENIX Security Symposium, 2012, Sections 2.1 and 3.3. -/
public theorem_wanted gcd_n_eq_of_shared_prime_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd Computability.encodingNatBool
        Computability.encodingNatBool).encode
      Computability.encodingNatBool.encode
      (fun x : ℕ × ℕ => Nat.gcd x.1 x.2)) ∧
    ∀ (k₁ k₂ : Key) (p q₁ q₂ : ℕ),
      ∀ (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
        (hn₁ : k₁.n = p * q₁) (hn₂ : k₂.n = p * q₂) (hqq : q₁ ≠ q₂),
      Nat.gcd k₁.n k₂.n = p ∧
        k₁.n / Nat.gcd k₁.n k₂.n = q₁ ∧
        k₂.n / Nat.gcd k₁.n k₂.n = q₂

end Cslib.Crypto.PublicKey.RSA.Key
