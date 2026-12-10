/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.RSA.ShamirTrick
public import MathlibExt.Computability.BinaryNatEncoding

namespace Cslib.Crypto.PublicKey.RSA

/-- **Polynomial-time Shamir root extraction.** For a positive modulus `N`, coprime natural
exponents `e`, `f`, a unit `w` modulo `N`, and a residue `y` with `w ^ e = y ^ f`, a single
polynomial-time function computes Bézout coefficients `s : ℕ`, `t : ℤ` with `es - ft = 1`
and the canonical representative of `x = y ^ s * w ^ (-t)`. This satisfies `x ^ e = y`, and
`x` is a unit whenever `y` is. The same identities hold for every valid coefficient pair.

Inputs are `(N, e, f, w.val, y.val)`; outputs are `(s, (negative, magnitude), x.val)`.
The sign and magnitude represent `t`; natural numbers use the existing binary encoding.
Polynomial time is measured in the total encoded input length. Only `w` is inverted:
`y` need not be a unit, `s` is nonnegative, and zero exponents and negative `t` are allowed.

Sources: A. Shamir, “On the Generation of Cryptographically Strong Pseudorandom Sequences”,
ACM Transactions on Computer Systems 1(1), 1983; D. Boneh and V. Shoup, *A Graduate Course in
Applied Cryptography*, version 0.6, 2023, Section 10.6.2, Theorem 10.6. -/
public theorem_wanted exists_polyTime_shamir_trick :
    ∃ extract : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × (Bool × ℕ) × ℕ,
      MetaMathlibExt.ComplexityTheory.IsPolyTime extract ∧
      ∀ (N : ℕ) (_hN : 0 < N) (e f : ℕ) (_hef : e.Coprime f)
        (w : (ZMod N)ˣ) (y : ZMod N) (_hwy : (w : ZMod N) ^ e = y ^ f),
        (let (s, (negative, magnitude), r) := extract (N, e, f, (w : ZMod N).val, y.val)
         let t : ℤ := if negative then -(magnitude : ℤ) else (magnitude : ℤ)
         (e : ℤ) * s - f * t = 1 ∧
           r < N ∧
           (r : ZMod N) = y ^ s * ((w ^ (-t) : (ZMod N)ˣ) : ZMod N) ∧
           (r : ZMod N) ^ e = y ∧
           (IsUnit y → IsUnit (r : ZMod N))) ∧
        ∀ (s : ℕ) (t : ℤ) (_hst : (e : ℤ) * s - f * t = 1),
          (y ^ s * ((w ^ (-t) : (ZMod N)ˣ) : ZMod N)) ^ e = y ∧
            (IsUnit y → IsUnit (y ^ s * ((w ^ (-t) : (ZMod N)ˣ) : ZMod N)))

end Cslib.Crypto.PublicKey.RSA
