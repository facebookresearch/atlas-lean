/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.SignatureSecurity
public import CSLibExt.Crypto.Signatures.Lamport

/-!
# Lamport's one-time signature scheme on bitstrings

`CSLibExt.Crypto.Signatures.Lamport` builds Lamport's scheme from a function `f : X → Y` on
finite types. This file writes it as bitstring algorithms (`Framework.bitSigScheme`), built from
a family `f` that assigns to each `n` a map `f n` from `n`-bit strings to bitstrings, for
`n`-bit messages at security parameter `n`. The secret key is a uniformly random `2n²`-bit
string, read as the `2n` keys `sk (i, b)` of `n` bits for `i < n` and bits `b`; the public key
encodes the list of their images `pk (i, b) = f n (sk (i, b))` (`Lamport.publicKey`); a signature
concatenates the keys `sk (i, m i)` (`Lamport.sign`); and verification checks
`Lamport.Verify`.

* `Lamport.block`, `Lamport.bitKey`: blocks of a bitstring and the secret key they form.
* `Lamport.bitGen`, `Lamport.bitSign`, `Lamport.bitVerify`: the three algorithms.
* `Lamport.bitScheme f n`: the scheme at security parameter `n`.

## References

* L. Lamport, *Constructing Digital Signatures from a One-Way Function*, Technical Report CSL-98,
  SRI International, 1979.
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.Lamport

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode)

local notation "Bits" => List Bool

/-- **Blocks of a bitstring.** For natural numbers $n$ and $k$ and a bitstring $w$, the $k$-th
$n$-bit block of $w$ is the $n$-bit string whose bit $j < n$ is the entry of $w$ at position
$kn + j$, or false if $w$ has no entry there. -/
def block (n k : ℕ) (w : Bits) : Fin n → Bool := fun j => w.getD (k * n + j.val) false

/-- **Lamport secret key of a bitstring.** For $n \in \mathbb{N}$ and a bitstring $r$, the
Lamport secret key of $r$ assigns to each position $i < n$ and bit $b$ the $(2i + b)$-th $n$-bit
block of $r$ (`Lamport.block`), with false read as $0$ and true as $1$. -/
def bitKey (n : ℕ) (r : Bits) : Fin n × Bool → Fin n → Bool :=
  fun ib => block n (2 * ib.1.val + ib.2.toNat) r

/-- **Lamport key generation on bitstrings.** Let $f$ assign to each $n \in \mathbb{N}$ and each
$n$-bit string $x$ a bitstring $f_n(x)$. On a pair $(u, r)$ of bitstrings, with $n$ the length of
$u$, key generation outputs the pair of the public key $p$ and the secret key $r$. Here $p$ is
the bitstring encoding (`bitEncode`) of the list
$pk(0, 0), pk(0, 1), \dots, pk(n - 1, 0), pk(n - 1, 1)$ of bitstrings, where
$pk(i, b) = f_n(sk(i, b))$ is the Lamport public key (`Lamport.publicKey`) of the Lamport secret
key $sk$ of $r$ (`Lamport.bitKey`).

Source: L. Lamport, "Constructing Digital Signatures from a One-Way Function", Technical Report
CSL-98, SRI International, 1979. -/
def bitGen (f : (n : ℕ) → (Fin n → Bool) → Bits) (x : Bits × Bits) : Bits × Bits :=
  (bitEncode (List.ofFn fun i : Fin x.1.length =>
      [publicKey (f x.1.length) (bitKey x.1.length x.2) (i, false),
        publicKey (f x.1.length) (bitKey x.1.length x.2) (i, true)]).flatten, x.2)

/-- **Lamport signing on bitstrings.** On a quadruple $(u, s, w, r)$ of bitstrings, with $n$ the
length of $u$, let $m$ be the $n$-bit message formed by the first $n$ bits of $w$, missing bits
false, and $sk$ the Lamport secret key of $s$ (`Lamport.bitKey`). Signing outputs the
concatenation of the $n$-bit strings $\sigma_0, \dots, \sigma_{n-1}$ of the Lamport signature
$\sigma_i = sk(i, m_i)$ of $m$ under $sk$ (`Lamport.sign`). It does not read $r$.

Source: L. Lamport, "Constructing Digital Signatures from a One-Way Function", Technical Report
CSL-98, SRI International, 1979. -/
def bitSign (x : Bits × Bits × Bits × Bits) : Bits :=
  (List.ofFn fun i : Fin x.1.length =>
    List.ofFn (sign (bitKey x.1.length x.2.1) (fun j => x.2.2.1.getD j.val false) i)).flatten

/-- **Lamport verification on bitstrings.** Let $f$ assign to each $n \in \mathbb{N}$ and each
$n$-bit string $x$ a bitstring $f_n(x)$. On a quadruple $(u, p, w, s)$ of bitstrings, with $n$
the length of $u$, let $pk(i, b)$ be the entry at position $2i + b$ of the list of bitstrings
that $p$ encodes (`bitDecode`), or the empty bitstring if $p$ encodes no list or the list has no
such entry; let $m$ be the $n$-bit message formed by the first $n$ bits of $w$, and $\sigma_i$
the $i$-th $n$-bit block of $s$ (`Lamport.block`), missing bits false in both. Verification
accepts exactly when $f_n(\sigma_i) = pk(i, m_i)$ for every $i < n$ (`Lamport.Verify`).

Source: L. Lamport, "Constructing Digital Signatures from a One-Way Function", Technical Report
CSL-98, SRI International, 1979. -/
def bitVerify (f : (n : ℕ) → (Fin n → Bool) → Bits) (x : Bits × Bits × Bits × Bits) : Bool :=
  decide (Verify (ℓ := x.1.length) (f x.1.length)
    (fun ib => ((bitDecode (α := List Bits) x.2.1).getD []).getD (2 * ib.1.val + ib.2.toNat) [])
    (fun j => x.2.2.1.getD j.val false) (fun i => block x.1.length i.val x.2.2.2))

/-- **Lamport's scheme on bitstrings.** Let $f$ assign to each $n \in \mathbb{N}$ and each
$n$-bit string $x$ a bitstring $f_n(x)$. At security parameter $n$, Lamport's scheme built from
$f$ is the signature scheme (`Framework.bitSigScheme`) of the algorithms `Lamport.bitGen f`,
`Lamport.bitSign` and `Lamport.bitVerify f` for $n$-bit messages, with $2n^2$ key-generation coins
and no signing coins. So the secret key is a uniformly random $2n^2$-bit string, whose $n$-bit
blocks $sk(i, b)$ are $2n$ independent uniformly random $n$-bit strings; the public key encodes
the list of their images $pk(i, b) = f_n(sk(i, b))$; the signature on a message $m$ is the
concatenation of $sk(0, m_0), \dots, sk(n - 1, m_{n-1})$; and a bitstring is a valid signature
on $m$ when its $n$-bit blocks $\sigma_i$ satisfy $f_n(\sigma_i) = pk(i, m_i)$ for every $i < n$.

Source: L. Lamport, "Constructing Digital Signatures from a One-Way Function", Technical Report
CSL-98, SRI International, 1979. -/
noncomputable def bitScheme (f : (n : ℕ) → (Fin n → Bool) → Bits) (n : ℕ) :
    Framework.SigScheme (Fin ((Polynomial.X : Polynomial ℕ).eval n) → Bool) Bits Bits Bits :=
  Framework.bitSigScheme Polynomial.X (2 * Polynomial.X ^ 2) 0 (bitGen f) bitSign (bitVerify f) n

end Cslib.Crypto.Signatures.Lamport
