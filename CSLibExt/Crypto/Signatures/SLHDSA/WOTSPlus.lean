/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.SLHDSA.AddressedHashes
public import CSLibExt.Foundations.Data.ByteCodec.Basic

/-!
# WOTS+ one-time signatures

The Winternitz one-time signature scheme WOTS+ of FIPS 205 §5, over the tweakable hash calls
`AddressedHashes` and the canonical addresses `Address` of the module on SLH-DSA addresses:

* the parameters `WOTS.len₁`, `WOTS.len₂` and `WOTS.len` for `w = 2 ^ lgw` (Equations 5.1–5.4);
* the chain function `WOTS.chain` (Algorithm 5), with `WOTS.chain_add`: running a chain for
  `s` steps and then `t` more steps from where it stopped runs it for `s + t` steps;
* the secret values `WOTS.sk` and the public key `WOTS.pkGen` (Algorithm 6);
* the base-`2 ^ b` digits `base2b` of a byte string, with bits beyond its end read as zero
  (Algorithm 4), and the digits `WOTS.digits` of a message followed by those of its checksum
  (Algorithm 7, lines 1–7), written with the big-endian codecs `Cslib.ofBytesBE` and
  `Cslib.toBytesBE`;
* signing `WOTS.sign` (Algorithm 7), public-key reconstruction `WOTS.pkFromSig` (Algorithm 8)
  and verification `WOTS.verify`, which compares the reconstructed key with the public key.

The WOTS+ address `ADRS` of FIPS 205, of type `WOTS_HASH` with its layer, tree and key pair
addresses set, is given here by those three fields. The chain, PRF and public-key addresses are the
`Address.wotsHash`, `Address.wotsPRF` and `Address.wotsPK` addresses with the same fields, and
indices enter 32-bit address words through `BitVec.ofNat 32`.

## References

* [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
  Standard* (FIPS 205, §4.4, Algorithm 4, p. 16; §5, Equations 5.1–5.4 and Algorithms 5–8,
  pp. 17–21)][nist2024fips205]
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.SLHDSA

/-- **Base-$2^b$ digits of a byte string.** Let $X = x_0 x_1 \dots x_{k-1}$ be a string of $k$
bytes with big-endian value $N = x_0 \cdot 256^{k-1} + \dots + x_{k-2} \cdot 256 + x_{k-1}$, and
let $b$ and $\ell$ be natural numbers. The list $\mathrm{base\_2b}(X, b, \ell)$ has the $\ell$
integers $\lfloor N \cdot 2^{(j+1)b} / 2^{8k} \rfloor \bmod 2^b$ for $j = 0, \dots, \ell - 1$, in
that order: digit $j$ has the big-endian bits $jb, \dots, (j+1)b - 1$ of $X$, counted from the
most significant bit of $x_0$, a bit beyond the end of $X$ being read as $0$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §4.4, Algorithm 4, p. 16)][nist2024fips205], stated there, for
$X$ of at least $\lceil \ell b / 8 \rceil$ bytes, as the integers whose $b$-bit big-endian
representations make up the first $\ell b$ bits of $X$, and computed digit by digit from a
running buffer of input bits. -/
def base2b (X : List UInt8) (b outLen : Nat) : List Nat :=
  List.ofFn fun j : Fin outLen =>
    Cslib.ofBytesBE X * 2 ^ ((j.val + 1) * b) / 2 ^ (8 * X.length) % 2 ^ b

namespace WOTS

/-- **WOTS+ message length.** For the security parameter $n$ (in bytes) and $\lg w$ bits per
hash chain, so that $w = 2^{\lg w}$, the number of base-$w$ digits of an $n$-byte message is
$\mathrm{len}_1 = \lfloor (8n + \lg w - 1) / \lg w \rfloor$, with division by $0$ giving $0$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5, Equation 5.2, p. 17; §3.1, Algorithm 1, line 2,
p. 10)][nist2024fips205], stated there as $\lceil 8n / \lg w \rceil$ and computed in this form in
Algorithm 1. -/
def len₁ (n lgw : Nat) : Nat := (8 * n + lgw - 1) / lgw

/-- **WOTS+ checksum length.** For the security parameter $n$ and $\lg w$ bits per hash chain,
so that $w = 2^{\lg w}$, the number of base-$w$ digits of the checksum is
$\mathrm{len}_2 = \lfloor \lfloor \log_2(\mathrm{len}_1 (w - 1)) \rfloor / \lg w \rfloor + 1$,
where $\mathrm{len}_1 = \lfloor (8n + \lg w - 1) / \lg w \rfloor$ is the number of digits of the
message, $\lfloor \log_2 0 \rfloor$ is read as $0$, and division by $0$ gives $0$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5, Equation 5.3, p. 17)][nist2024fips205], stated there as
$\lfloor \log_2(\mathrm{len}_1 (w - 1)) / \lg w \rfloor + 1$. -/
def len₂ (n lgw : Nat) : Nat := Nat.log2 (len₁ n lgw * (2 ^ lgw - 1)) / lgw + 1

/-- **WOTS+ length.** For the security parameter $n$ and $\lg w$ bits per hash chain, so that
$w = 2^{\lg w}$, the number of hash chains, secret values and signature values is
$\mathrm{len} = \mathrm{len}_1 + \mathrm{len}_2$, where
$\mathrm{len}_1 = \lfloor (8n + \lg w - 1) / \lg w \rfloor$ and
$\mathrm{len}_2 = \lfloor \lfloor \log_2(\mathrm{len}_1 (w - 1)) \rfloor / \lg w \rfloor + 1$ are
the numbers of digits of the message and of the checksum, $\lfloor \log_2 0 \rfloor$ is read as
$0$, and division by $0$ gives $0$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5, Equation 5.4, p. 17)][nist2024fips205]. -/
def len (n lgw : Nat) : Nat := len₁ n lgw + len₂ n lgw

variable {l t n m : Nat} (H : AddressedHashes (Address l t) n m)

/-- **WOTS+ chain function.** Let $\mathbf{F}$ be the one-block tweakable hash of SLH-DSA, which
maps a public seed, an address and an $n$-byte block to an $n$-byte block, let $\mathit{seed}$
be the public seed, and fix the layer, tree, key pair and chain address words of a WOTS hash
address. For an $n$-byte block $X$ and natural numbers $i$ and $s$, $\mathrm{chain}(X, i, s)$
applies $\mathbf{F}$ to $X$ for $j = i, i + 1, \dots, i + s - 1$ in turn, each time with the hash
address word set to $j \bmod 2^{32}$. That is, $\mathrm{chain}(X, i, 0) = X$ and
$\mathrm{chain}(X, i, s + 1) = \mathbf{F}(\mathit{seed}, \mathrm{ADRS}_{i+s}, Y)$, where
$Y = \mathrm{chain}(X, i, s)$ and $\mathrm{ADRS}_{i+s}$ is the WOTS hash address with hash
address word $(i + s) \bmod 2^{32}$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5, Algorithm 5, p. 18)][nist2024fips205]. -/
def chain (seed : Vector UInt8 n) (layer : BitVec l) (tree : BitVec t)
    (keyPair chainAddr : BitVec 32) (X : Vector UInt8 n) (i : Nat) : Nat → Vector UInt8 n
  | 0 => X
  | s + 1 => H.f seed (.wotsHash layer tree keyPair chainAddr (BitVec.ofNat 32 (i + s)))
      (chain seed layer tree keyPair chainAddr X i s)

/-- **Additivity of WOTS+ chains.** Let $\mathbf{F}$ be the one-block tweakable hash of SLH-DSA,
let $\mathit{seed}$ be a public seed, and fix the layer, tree, key pair and chain address words
of a WOTS hash address. Write $\mathrm{chain}(X, i, s)$ for the result of applying $\mathbf{F}$
to the $n$-byte block $X$ for $j = i, \dots, i + s - 1$ in turn, each time with the hash
address word set to $j \bmod 2^{32}$. Then for every block $X$ and all natural numbers $i$, $s$
and $t$,
$\mathrm{chain}(\mathrm{chain}(X, i, s), i + s, t) = \mathrm{chain}(X, i, s + t)$.

Source: derived here, for the chain function of [National Institute of Standards and
Technology, *Stateless Hash-Based Digital Signature Standard* (FIPS 205, §5, Algorithm 5,
p. 18)][nist2024fips205]. -/
theorem chain_add (seed : Vector UInt8 n) (layer : BitVec l) (tree : BitVec t)
    (keyPair chainAddr : BitVec 32) (X : Vector UInt8 n) (i s t : Nat) :
    chain H seed layer tree keyPair chainAddr (chain H seed layer tree keyPair chainAddr X i s)
      (i + s) t = chain H seed layer tree keyPair chainAddr X i (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, chain, chain, ih, Nat.add_assoc]

/-- **WOTS+ secret values.** Let $\mathbf{PRF}$ be the addressed pseudorandom function of
SLH-DSA, which maps a public seed, a secret seed and an address to an $n$-byte value. For the
secret seed $\mathit{SK.seed}$, the public seed $\mathit{PK.seed}$ and the layer, tree and key
pair address words of a WOTS+ key, the secret value of chain $i$ is
$\mathit{sk}_i = \mathbf{PRF}(\mathit{PK.seed}, \mathit{SK.seed}, \mathrm{ADRS})$, where
$\mathrm{ADRS}$ is the WOTS PRF address with those words and chain address word $i \bmod 2^{32}$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5.1, Algorithm 6, lines 1–6, p. 18)][nist2024fips205]. -/
def sk (skSeed pkSeed : Vector UInt8 n) (layer : BitVec l) (tree : BitVec t)
    (keyPair : BitVec 32) (i : Nat) : Vector UInt8 n :=
  H.prf pkSeed skSeed (.wotsPRF layer tree keyPair (BitVec.ofNat 32 i))

/-- **WOTS+ public key.** Let $w = 2^{\lg w}$ and let $\mathrm{len}$ be the WOTS+ length for
the security parameter $n$. For the secret seed $\mathit{SK.seed}$, the public seed
$\mathit{PK.seed}$ and the layer, tree and key pair address words of a WOTS+ key, let
$\mathit{sk}_i$ be the secret value of chain $i$ (the addressed PRF of the seeds under the
WOTS PRF address with chain address word $i \bmod 2^{32}$), and let
$\mathit{pk}_i = \mathrm{chain}(\mathit{sk}_i, 0, w - 1)$ be the end of chain $i$, the chain
function of the WOTS hash address with chain address word $i \bmod 2^{32}$. The public key is
$\mathbf{T}_{\mathrm{len}}(\mathit{PK.seed}, \mathrm{ADRS}, P)$, the multi-block tweakable
hash of the concatenation $P = \mathit{pk}_0 \| \dots \| \mathit{pk}_{\mathrm{len}-1}$ under the
WOTS public-key address $\mathrm{ADRS}$ with the same layer, tree and key pair words.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5.1, Algorithm 6, p. 18)][nist2024fips205]. -/
def pkGen (lgw : Nat) (skSeed pkSeed : Vector UInt8 n) (layer : BitVec l) (tree : BitVec t)
    (keyPair : BitVec 32) : Vector UInt8 n :=
  H.t (len n lgw) pkSeed (.wotsPK layer tree keyPair) (Vector.flatten (Vector.ofFn
    fun i : Fin (len n lgw) => chain H pkSeed layer tree keyPair (BitVec.ofNat 32 i.val)
      (sk H skSeed pkSeed layer tree keyPair i.val) 0 (2 ^ lgw - 1)))

/-- **WOTS+ message and checksum digits.** Let $w = 2^{\lg w}$, and let $\mathrm{len}_1$ and
$\mathrm{len}_2$ be the WOTS+ message and checksum lengths for the security parameter $n$. For a
string $X$ of $k$ bytes with big-endian value $N$ and natural numbers $b$ and $\ell$, let
$\mathrm{base\_2b}(X, b, \ell)$ be the list of the $\ell$ integers
$\lfloor N \cdot 2^{(j+1)b} / 2^{8k} \rfloor \bmod 2^b$ for $j = 0, \dots, \ell - 1$. For an
$n$-byte message $M$, let $m_0, \dots, m_{\mathrm{len}_1 - 1}$ be the digits
$\mathrm{base\_2b}(M, \lg w, \mathrm{len}_1)$, and let $c = \sum_i (w - 1 - m_i)$ be the
checksum. Shift $c$ left by $(8 - (\mathrm{len}_2 \lg w \bmod 8)) \bmod 8$ bits, write the result
modulo $2^{8B}$ as a big-endian string $C$ of $B = \lfloor (\mathrm{len}_2 \lg w + 7) / 8 \rfloor$
bytes, and append the $\mathrm{len}_2$ digits $\mathrm{base\_2b}(C, \lg w, \mathrm{len}_2)$ to
$m_0, \dots, m_{\mathrm{len}_1 - 1}$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5.2, Algorithm 7, lines 1–7, p. 20)][nist2024fips205], with the
checksum written there by toByte (§4.4, Algorithm 3, p. 15) as
$\lceil \mathrm{len}_2 \lg w / 8 \rceil$ bytes. -/
def digits (lgw : Nat) (M : Vector UInt8 n) : List Nat :=
  let msg := base2b M.toList lgw (len₁ n lgw)
  let csum := (msg.map fun d => 2 ^ lgw - 1 - d).sum
  let bytes := (len₂ n lgw * lgw + 7) / 8
  msg ++ base2b (Cslib.toBytesBE bytes (csum <<< ((8 - len₂ n lgw * lgw % 8) % 8))) lgw
    (len₂ n lgw)

/-- **WOTS+ signature.** Let $w = 2^{\lg w}$ and let $\mathrm{len}$ be the WOTS+ length for
the security parameter $n$. For an $n$-byte message $M$, the secret seed $\mathit{SK.seed}$, the
public seed $\mathit{PK.seed}$ and the layer, tree and key pair address words of a WOTS+ key,
let $d_0, \dots, d_{\mathrm{len}-1}$ be the base-$w$ digits of $M$ followed by those of its
checksum, and let $\mathit{sk}_i$ be the secret value of chain $i$ (the addressed PRF of the
seeds under the WOTS PRF address with chain address word $i \bmod 2^{32}$). The signature is
the array of
the $\mathrm{len}$ blocks $\sigma_i = \mathrm{chain}(\mathit{sk}_i, 0, d_i)$, each computed with
the chain function of the WOTS hash address with chain address word $i \bmod 2^{32}$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5.2, Algorithm 7, p. 20)][nist2024fips205]. -/
def sign (lgw : Nat) (M skSeed pkSeed : Vector UInt8 n) (layer : BitVec l) (tree : BitVec t)
    (keyPair : BitVec 32) : Vector (Vector UInt8 n) (len n lgw) :=
  Vector.ofFn fun i : Fin (len n lgw) => chain H pkSeed layer tree keyPair (BitVec.ofNat 32 i.val)
    (sk H skSeed pkSeed layer tree keyPair i.val) 0 ((digits lgw M).getD i.val 0)

/-- **WOTS+ public key from a signature.** Let $w = 2^{\lg w}$ and let $\mathrm{len}$ be the
WOTS+ length for the security parameter $n$. For a signature, an array of $\mathrm{len}$
$n$-byte blocks $\sigma_i$, an $n$-byte message $M$, the public seed $\mathit{PK.seed}$ and the
layer, tree and key pair address words of a WOTS+ key, let $d_0, \dots, d_{\mathrm{len}-1}$ be
the base-$w$ digits of $M$ followed by those of its checksum. Continue chain $i$ from
$\sigma_i$: $\mathit{pk}_i = \mathrm{chain}(\sigma_i, d_i, w - 1 - d_i)$, with the chain
function of the WOTS hash address with chain address word $i \bmod 2^{32}$. The reconstructed
key is
$\mathbf{T}_{\mathrm{len}}(\mathit{PK.seed}, \mathrm{ADRS}, P)$, the multi-block tweakable
hash of the concatenation $P = \mathit{pk}_0 \| \dots \| \mathit{pk}_{\mathrm{len}-1}$ under the
WOTS public-key address $\mathrm{ADRS}$ with the same layer, tree and key pair words.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital
Signature Standard* (FIPS 205, §5.3, Algorithm 8, p. 21)][nist2024fips205]. -/
def pkFromSig (lgw : Nat) (sig : Vector (Vector UInt8 n) (len n lgw)) (M pkSeed : Vector UInt8 n)
    (layer : BitVec l) (tree : BitVec t) (keyPair : BitVec 32) : Vector UInt8 n :=
  H.t (len n lgw) pkSeed (.wotsPK layer tree keyPair) (Vector.flatten (Vector.ofFn
    fun i : Fin (len n lgw) =>
      let d := (digits lgw M).getD i.val 0
      chain H pkSeed layer tree keyPair (BitVec.ofNat 32 i.val) (sig.get i) d (2 ^ lgw - 1 - d)))

/-- **WOTS+ verification.** For a WOTS+ public key $\mathit{pk}$, a signature (an array of
$\mathrm{len}$ $n$-byte blocks), an $n$-byte message $M$, the public seed $\mathit{PK.seed}$ and
the layer, tree and key pair address words of the key, verification accepts exactly when the
public key reconstructed from the signature and $M$ (continuing each chain $i$ from the
signature block to its end, $w - 1$, and compressing the ends with $\mathbf{T}_{\mathrm{len}}$
under the WOTS public-key address) equals $\mathit{pk}$.

Source: introduced here, for the verification that [National Institute of Standards and
Technology, *Stateless Hash-Based Digital Signature Standard* (FIPS 205, §5.3,
p. 21)][nist2024fips205] describes, where verification succeeds when the computed public-key
value is the correct one. -/
def verify (lgw : Nat) (pk : Vector UInt8 n) (sig : Vector (Vector UInt8 n) (len n lgw))
    (M pkSeed : Vector UInt8 n) (layer : BitVec l) (tree : BitVec t) (keyPair : BitVec 32) :
    Bool :=
  decide (pkFromSig H lgw sig M pkSeed layer tree keyPair = pk)

end WOTS

end Cslib.Crypto.Signatures.SLHDSA
