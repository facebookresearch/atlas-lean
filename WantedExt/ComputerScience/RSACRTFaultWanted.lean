/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.RSA

/-!
# Fault attack on RSA-CRT signing
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.Key

/-- **Fault attack on RSA-CRT signing.** Let an RSA key have modulus $N = pq$, distinct odd
primes $p, q$, and exponents satisfying $ed \equiv 1 \pmod{\varphi(N)}$. Let $\sigma_0$ be
`Key.crtDecrypt` applied to $h$ with exponents $d \bmod (p-1)$ and $d \bmod (q-1)$;
`Key.crtDecrypt_eq` identifies this correct signature with $h^d \bmod N$.

If a fault changes only the mod-$p$ half, so that $x_q = \sigma_0 \bmod q$ and
$x_p \ne \sigma_0 \bmod p$, recombine the faulty halves as
$\sigma = x_q + q(q^{-1}(x_p-x_q) \bmod p)$. Then $\gcd(\sigma^e-h,N) = q$.
The residues are represented by `ZMod.val`, and subtraction in the gcd is in $\mathbb{Z}$.

Sources: D. Boneh, R. A. DeMillo and R. J. Lipton, "On the Importance of Checking
Cryptographic Protocols for Faults", EUROCRYPT 1997, LNCS 1233; D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*, version 0.6, 2023. -/
theorem_wanted crtSigning_fault_gcd (key : Key) (hp : 2 < key.p) (hq : 2 < key.q)
    (hed : key.e * key.d ≡ 1 [MOD Nat.totient key.n]) (h : ZMod key.n) :
    let σ₀ := key.crtDecrypt (key.d % (key.p - 1)) (key.d % (key.q - 1)) h
    ∀ (xp : ZMod key.p) (xq : ZMod key.q)
      (hxq : xq = (key.crt σ₀).2) (hxp : xp ≠ (key.crt σ₀).1),
      let σ := xq.val + key.q *
        ((key.q : ZMod key.p)⁻¹ * (xp - (xq.val : ZMod key.p))).val
      Int.gcd ((σ : ℤ) ^ key.e - (h.val : ℤ)) (key.n : ℤ) = key.q

end Cslib.Crypto.PublicKey.RSA.Key

end
