/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Signatures.LamportBitstring

/-!
# Secure signatures and one-way functions: wanted

Signature schemes are those of polynomial-time bitstring algorithms (`Framework.bitSigScheme`),
correct in the sense of `SigScheme.Correct`, and security is existential unforgeability against
polynomial-time forgers with a bounded number of signing queries (`Framework.PolyTimeSigSecure`).

* `exists_isOneWayFunction_of_polyTimeSigSecure` (wanted): a correct signature scheme that is
  one-time or many-time secure gives a one-way function family that agrees with the map from
  key-generation coins to the public key.
* `Lamport.bitScheme_polyTimeSigSecure` (wanted): Lamport's scheme built from a one-way function
  family (`Lamport.bitScheme`) is a correct, one-time secure signature scheme of polynomial-time
  algorithms for `n`-bit messages.
* `exists_polyTimeSigSecure_iff_exists_isOneWayFunction` (wanted): correct one-time secure
  signature schemes of polynomial-time algorithms for `n`-bit messages exist if and only if
  one-way function families exist.
-/

@[expose] public section

namespace Cslib.Crypto.Signatures

open Cslib.Crypto.Framework
open Cslib.Complexity.Classes (IsOneWayFunction)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

local notation "Bits" => List Bool

/-- **Secure signatures imply one-way functions.** Let $\ell$, $q_G$ and $q_S$ be polynomials with
natural-number coefficients and let $G$, $S$ and $V$ be polynomial-time computable functions on
bitstrings. Consider their signature scheme (`Framework.bitSigScheme`) for $\ell(n)$-bit
messages, with $q_G(n)$ key-generation coins and $q_S(n)$ signing coins. Assume that it is
correct at every security parameter $n$ (`SigScheme.Correct`): for every key pair $(pk, sk)$ that
key generation can output, every message $m$ and every signature $\sigma$ that signing $m$ with
$sk$ can output, $\sigma$ is valid on $m$ for $pk$. Assume also that it is existentially
unforgeable against polynomial-time forgers (`Framework.PolyTimeSigSecure`) under a one-time
chosen-message attack, with at most one signing query, or under a many-time one, with at most
$p(n)$ signing queries for every polynomial $p$ with natural-number coefficients. Then there is
a one-way function family $f$ (`IsOneWayFunction`) that agrees with the map from key-generation
coins to the public key at every coin length: for every $n$ and every $q_G(n)$-bit string $r$,
$f_{q_G(n)}(r)$ is the public key, the first component of $G(1^n, r)$, where $1^n$ is the string
of $n$ true bits. In particular, one-way function families exist. Polynomial-time verification
(`_hV`) is part of being a signature scheme; the standard argument does not use it.

Source: J. Rompel, "One-Way Functions are Necessary and Sufficient for Secure Signatures",
Proceedings of the 22nd Annual ACM Symposium on Theory of Computing (STOC), 1990; O. Goldreich,
"Foundations of Cryptography, Volume 2: Basic Applications", Cambridge University Press, 2004. -/
public theorem_wanted exists_isOneWayFunction_of_polyTimeSigSecure (ℓ qG qS : Polynomial ℕ)
    (G : Bits × Bits → Bits × Bits) (S : Bits × Bits × Bits × Bits → Bits)
    (V : Bits × Bits × Bits × Bits → Bool) (hG : IsPolyTime G) (hS : IsPolyTime S)
    (_hV : IsPolyTime V) (hcorrect : ∀ n, (bitSigScheme ℓ qG qS G S V n).Correct)
    (hsecure : PolyTimeSigSecure ℓ (bitSigScheme ℓ qG qS G S V) 1 ∨
      ∀ p : Polynomial ℕ, PolyTimeSigSecure ℓ (bitSigScheme ℓ qG qS G S V) p) :
    ∃ f : (n : ℕ) → (Fin n → Bool) → Bits, IsOneWayFunction f ∧
      ∀ n (r : Fin (qG.eval n) → Bool), f (qG.eval n) r = (G (List.replicate n true, List.ofFn r)).1

/-- **One-way functions give one-time signatures.** Let $f$ be a one-way function family
(`IsOneWayFunction`), $f_n$ sending $n$-bit strings to bitstrings. Then Lamport's scheme built
from $f$ for $n$-bit messages (`Lamport.bitScheme`) is a one-time secure signature scheme: its key
generation, signing and verification algorithms `Lamport.bitGen f`, `Lamport.bitSign` and
`Lamport.bitVerify f` are polynomial-time computable, it is correct at every security parameter
$n$ (`SigScheme.Correct`), and it is existentially unforgeable against polynomial-time forgers
under a one-time chosen-message attack, with at most one signing query
(`Framework.PolyTimeSigSecure`).

Source: L. Lamport, "Constructing Digital Signatures from a One-Way Function", Technical Report
CSL-98, SRI International, 1979; O. Goldreich, "Foundations of Cryptography, Volume 2: Basic
Applications", Cambridge University Press, 2004. -/
public theorem_wanted Lamport.bitScheme_polyTimeSigSecure
    (f : (n : ℕ) → (Fin n → Bool) → Bits) (hf : IsOneWayFunction f) :
    IsPolyTime (Lamport.bitGen f) ∧ IsPolyTime Lamport.bitSign ∧
      IsPolyTime (Lamport.bitVerify f) ∧ (∀ n, (Lamport.bitScheme f n).Correct) ∧
        PolyTimeSigSecure Polynomial.X (Lamport.bitScheme f) 1

/-- **One-time signatures exist if and only if one-way functions exist.** The following are
equivalent. First, there are polynomials $q_G$ and $q_S$ with natural-number coefficients and
polynomial-time computable functions $G$, $S$ and $V$ on bitstrings whose signature scheme
(`Framework.bitSigScheme`) for $n$-bit messages at security parameter $n$, with $q_G(n)$
key-generation coins and $q_S(n)$ signing coins, is correct at every security parameter
(`SigScheme.Correct`) and existentially unforgeable against polynomial-time forgers under a
one-time chosen-message attack, with at most one signing query (`Framework.PolyTimeSigSecure`).
Second, there is a one-way function family (`IsOneWayFunction`).

Source: J. Rompel, "One-Way Functions are Necessary and Sufficient for Secure Signatures",
Proceedings of the 22nd Annual ACM Symposium on Theory of Computing (STOC), 1990; O. Goldreich,
"Foundations of Cryptography, Volume 2: Basic Applications", Cambridge University Press, 2004;
L. Lamport, "Constructing Digital Signatures from a One-Way Function", Technical Report CSL-98,
SRI International, 1979. -/
public theorem_wanted exists_polyTimeSigSecure_iff_exists_isOneWayFunction :
    (∃ (qG qS : Polynomial ℕ) (G : Bits × Bits → Bits × Bits)
        (S : Bits × Bits × Bits × Bits → Bits) (V : Bits × Bits × Bits × Bits → Bool),
        IsPolyTime G ∧ IsPolyTime S ∧ IsPolyTime V ∧
          (∀ n, (bitSigScheme Polynomial.X qG qS G S V n).Correct) ∧
          PolyTimeSigSecure Polynomial.X (bitSigScheme Polynomial.X qG qS G S V) 1) ↔
      ∃ f : (n : ℕ) → (Fin n → Bool) → Bits, IsOneWayFunction f

end Cslib.Crypto.Signatures
