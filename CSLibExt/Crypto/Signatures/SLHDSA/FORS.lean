/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.SLHDSA.AddressedHashes

/-!
# FORS few-time signatures

The few-time signature scheme FORS (forest of random subsets) of FIPS 205 §8, over the tweakable
hash calls `AddressedHashes` and the canonical addresses `Address` of the module on SLH-DSA
addresses. A FORS key has `k` trees of height `a`, so `2 ^ a` leaves each:

* `FORS.ValidParams k a`: `k ≥ 1`, `a ≥ 1` and `k * 2 ^ a ≤ 2 ^ 32`, so that every tree index
  fits the 32-bit tree-index word of an address;
* the secret values `FORS.sk` (Algorithm 14), the tree nodes `FORS.node` (Algorithm 15) and the
  public key `FORS.pkGen`, the multi-block hash of the `k` roots;
* `FORS.indices`, the `k` integers of `a` bits each read from a message digest (Algorithm 16,
  line 2);
* signing `FORS.sign` (Algorithm 16), which outputs one secret value and its authentication path
  per tree, and public-key reconstruction `FORS.pkFromSig` (Algorithm 17).

The FORS address `ADRS` of FIPS 205, of type `FORS_TREE` with layer address `0` and its tree and
key pair addresses set, is given here by those two fields. The node, public-key and secret-value
addresses are the `Address.forsTree`, `Address.forsRoots` and `Address.forsPRF` addresses with the
same fields, whose layer is zero by construction, and heights and tree indices enter 32-bit
address words through `BitVec.ofNat 32`, that is, modulo `2 ^ 32`. Addresses are passed by value.
No security statement is made.

## References

* [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
  Standard* (FIPS 205, §4.2, pp. 13–14; §4.4, Algorithm 4, p. 16; §8, Algorithms 14–17,
  pp. 29–32)][nist2024fips205]
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.SLHDSA

namespace FORS

/-- **FORS parameters.** FORS has $k$ trees of height $a$, each with $t = 2^a$ leaves, where
$k \ge 1$, $a \ge 1$ and $k \cdot 2^a \le 2^{32}$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
Standard* (FIPS 205, §8, p. 29, and §4.2, p. 13)][nist2024fips205], which takes $t = 2^a$ and counts
the tree indices of the nodes at height $z$ up to $k \cdot 2^{a-z} - 1$ in a 4-byte word; the
conditions $k \ge 1$, $a \ge 1$ and $k \cdot 2^a \le 2^{32}$ are not stated there and are introduced
here, the bound so that every tree index fits that word. -/
def ValidParams (k a : Nat) : Prop := 1 ≤ k ∧ 1 ≤ a ∧ k * 2 ^ a ≤ 2 ^ 32

variable {l t n m : Nat} (H : AddressedHashes (Address l t) n m)

/-- **FORS secret values.** Let $\mathbf{PRF}$ be the addressed pseudorandom function of SLH-DSA,
which maps a public seed, a secret seed and an address to an $n$-byte value. For the secret seed
$\mathit{SK.seed}$, the public seed $\mathit{PK.seed}$ and the tree and key pair address words of a
FORS key, the secret value with index $j$ is
$\mathit{sk}_j = \mathbf{PRF}(\mathit{PK.seed}, \mathit{SK.seed}, \mathrm{ADRS})$, where
$\mathrm{ADRS}$ is the FORS PRF address with those words, tree height $0$ and tree index word
$j \bmod 2^{32}$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
Standard* (FIPS 205, §8.1, Algorithm 14, p. 29)][nist2024fips205]. -/
def sk (skSeed pkSeed : Vector UInt8 n) (tree : BitVec t) (keyPair : BitVec 32) (j : Nat) :
    Vector UInt8 n :=
  H.prf pkSeed skSeed (.forsPRF tree keyPair (BitVec.ofNat 32 j))

/-- **FORS tree nodes.** Let $\mathbf{F}$ and $\mathbf{H}$ be the one-block and two-block tweakable
hashes of SLH-DSA, which map a public seed, an address and an $n$-byte, respectively $2n$-byte,
input to an $n$-byte block. For the secret seed $\mathit{SK.seed}$, the public seed
$\mathit{PK.seed}$ and the tree and key pair address words of a FORS key, write
$\mathrm{ADRS}[z, i]$ for the FORS tree address with those words, tree height word $z \bmod 2^{32}$
and tree index word $i \bmod 2^{32}$, and $\mathit{sk}_i$ for the secret value with index $i$ (the
addressed PRF of the seeds under the FORS PRF address with tree index word $i \bmod 2^{32}$). The
node with height $z$ and index $i$ is
$N(i, 0) = \mathbf{F}(\mathit{PK.seed}, \mathrm{ADRS}[0, i], \mathit{sk}_i)$ and
$N(i, z) = \mathbf{H}(\mathit{PK.seed}, \mathrm{ADRS}[z, i], N(2i, z - 1) \| N(2i + 1, z - 1))$ for
$z \ge 1$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
Standard* (FIPS 205, §8.2, Algorithm 15, p. 30)][nist2024fips205], stated there for $z \le a$ and
$i < k \cdot 2^{a-z}$. -/
def node (skSeed pkSeed : Vector UInt8 n) (tree : BitVec t) (keyPair : BitVec 32) :
    Nat → Nat → Vector UInt8 n
  | 0, i => H.f pkSeed (.forsTree tree keyPair 0 (BitVec.ofNat 32 i))
      (sk H skSeed pkSeed tree keyPair i)
  | z + 1, i => H.h pkSeed (.forsTree tree keyPair (BitVec.ofNat 32 (z + 1)) (BitVec.ofNat 32 i))
      ((node skSeed pkSeed tree keyPair z (2 * i) ++
        node skSeed pkSeed tree keyPair z (2 * i + 1)).cast (Nat.two_mul n).symm)

/-- **FORS public key.** Let $\mathbf{T}_k$ be the multi-block tweakable hash of SLH-DSA on $k$
blocks of $n$ bytes. For $k$ trees of height $a$, the secret seed $\mathit{SK.seed}$, the public
seed $\mathit{PK.seed}$ and the tree and key pair address words of a FORS key, let $N(i, a)$ be the
root of tree $i < k$, the FORS tree node with height $a$ and index $i$. The public key is
$\mathbf{T}_k(\mathit{PK.seed}, \mathrm{ADRS}, N(0, a) \| \cdots \| N(k - 1, a))$, where
$\mathrm{ADRS}$ is the FORS roots address with the same tree and key pair words.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
Standard* (FIPS 205, §8, p. 29, and §8.4, Algorithm 17, lines 21–24, p. 32)][nist2024fips205], where
the roots of the $k$ trees are hashed together to form the public key, with the hash call and
address of Algorithm 17, lines 21–24. -/
def pkGen (k a : Nat) (skSeed pkSeed : Vector UInt8 n) (tree : BitVec t) (keyPair : BitVec 32) :
    Vector UInt8 n :=
  H.t k pkSeed (.forsRoots tree keyPair) (Vector.flatten (Vector.ofFn
    fun i : Fin k => node H skSeed pkSeed tree keyPair a i.val))

/-- **FORS indices of a message digest.** For a byte string $\mathit{md}$, read as a string of bits
with the bytes in order and each byte most significant bit first, and natural numbers $k$ and $a$,
the array of $k$ indices has as entry $i < k$ the integer whose $a$ binary digits, most significant
first, are bits $i a, \dots, (i + 1) a - 1$ of $\mathit{md}$. A bit beyond the end of $\mathit{md}$
is read as $0$.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
Standard* (FIPS 205, §8.3, Algorithm 16, line 2, p. 31, and §4.4, Algorithm 4, p.
16)][nist2024fips205], where the indices are the base-$2^a$ representation of the first $k a$ bits
of $\mathit{md}$, stated there for $\mathit{md}$ of at least $\lceil k a / 8 \rceil$ bytes, so that
no bit beyond its end is read, and computed digit by digit from a running buffer of input bytes. -/
def indices (k a : Nat) (md : List UInt8) : Vector Nat k :=
  Vector.ofFn fun i : Fin k => (List.range a).foldl (fun acc q =>
    2 * acc + ((md.getD ((i.val * a + q) / 8) 0).toNat >>> (7 - (i.val * a + q) % 8)) % 2) 0

/-- **FORS signature.** For $k$ trees of height $a$, a message digest $\mathit{md}$, the secret seed
$\mathit{SK.seed}$, the public seed $\mathit{PK.seed}$ and the tree and key pair address words of a
FORS key, let $\mathit{indices}[i]$, for $i < k$, be the integer whose $a$ binary digits, most
significant first, are bits $i a, \dots, (i + 1) a - 1$ of $\mathit{md}$ (read with each byte most
significant bit first), a bit beyond the end of $\mathit{md}$ being read as $0$, let $\mathit{sk}_j$
be the secret value with index $j$ (the addressed PRF of the seeds under the FORS PRF address with
tree index word $j \bmod 2^{32}$), and let $N(i, z)$ be the FORS tree node with height $z$ and index
$i$. The signature is the array of the $k (a + 1)$ blocks of $n$ bytes made of, for
$i = 0, \dots, k - 1$ in turn, the secret value $\mathit{sk}_{i \cdot 2^a + \mathit{indices}[i]}$
followed by the authentication path
$\mathrm{AUTH}_i[j] = N(i \cdot 2^{a-j} + (\lfloor \mathit{indices}[i] / 2^j \rfloor \oplus 1), j)$
for $j = 0, \dots, a - 1$, where $\oplus 1$ flips the lowest bit.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
Standard* (FIPS 205, §8.3, Algorithm 16, p. 31)][nist2024fips205]. -/
def sign (k a : Nat) (md : List UInt8) (skSeed pkSeed : Vector UInt8 n) (tree : BitVec t)
    (keyPair : BitVec 32) : Vector (Vector UInt8 n) (k * (a + 1)) :=
  Vector.flatten (Vector.ofFn fun i : Fin k =>
    let x := (indices k a md).get i
    Vector.ofFn fun j : Fin (a + 1) =>
      Fin.cases (motive := fun _ => Vector UInt8 n)
        (sk H skSeed pkSeed tree keyPair (i.val * 2 ^ a + x))
        (fun j : Fin a =>
          node H skSeed pkSeed tree keyPair j.val (i.val * 2 ^ (a - j.val) + (x / 2 ^ j.val ^^^ 1)))
        j)

/-- **FORS public key from a signature.** Let $\mathbf{F}$, $\mathbf{H}$ and $\mathbf{T}_k$ be the
one-block, two-block and $k$-block tweakable hashes of SLH-DSA. For $k$ trees of height $a$, a
signature (an array of $k (a + 1)$ blocks of $n$ bytes, read as the blocks $\sigma_i$,
$\mathrm{AUTH}_i[0]$, …, $\mathrm{AUTH}_i[a - 1]$ for $i = 0, \dots, k - 1$ in turn), a message
digest $\mathit{md}$, the public seed $\mathit{PK.seed}$ and the tree and key pair address words of
a FORS key, let $\mathit{indices}[i]$, for $i < k$, be the integer whose $a$ binary digits, most
significant first, are bits $i a, \dots, (i + 1) a - 1$ of $\mathit{md}$ (read with each byte most
significant bit first), a bit beyond the end of $\mathit{md}$ being read as $0$. Write
$\mathbf{F}_\iota(x)$ for $\mathbf{F}(\mathit{PK.seed}, \mathrm{ADRS}[0, \iota], x)$ and
$\mathbf{H}_{z, \iota}(x)$ for $\mathbf{H}(\mathit{PK.seed}, \mathrm{ADRS}[z, \iota], x)$, where
$\mathrm{ADRS}[z, \iota]$ is the FORS tree address with the tree and key pair words, tree height
word $z \bmod 2^{32}$ and tree index word $\iota \bmod 2^{32}$. For each $i < k$, set
$\iota_0 = i \cdot 2^a + \mathit{indices}[i]$ and $\nu_0 = \mathbf{F}_{\iota_0}(\sigma_i)$; for
$j = 0, \dots, a - 1$, if $\lfloor \mathit{indices}[i] / 2^j \rfloor$ is even, set
$\iota_{j+1} = \lfloor \iota_j / 2 \rfloor$ and
$\nu_{j+1} = \mathbf{H}_{j + 1, \iota_{j+1}}(\nu_j \| \mathrm{AUTH}_i[j])$, and otherwise
$\iota_{j+1} = \lfloor (\iota_j - 1) / 2 \rfloor$, with truncated subtraction, and
$\nu_{j+1} = \mathbf{H}_{j + 1, \iota_{j+1}}(\mathrm{AUTH}_i[j] \| \nu_j)$. With $\nu^{(i)}_a$ the
final node of tree $i$, the reconstructed key is the multi-block hash
$\mathbf{T}_k(\mathit{PK.seed}, \mathrm{ADRS}, \nu^{(0)}_a \| \cdots \| \nu^{(k-1)}_a)$, where
$\mathrm{ADRS}$ is the FORS roots address with the same tree and key pair words.

Source: [National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
Standard* (FIPS 205, §8.4, Algorithm 17, p. 32)][nist2024fips205]. -/
def pkFromSig (k a : Nat) (sig : Vector (Vector UInt8 n) (k * (a + 1))) (md : List UInt8)
    (pkSeed : Vector UInt8 n) (tree : BitVec t) (keyPair : BitVec 32) : Vector UInt8 n :=
  H.t k pkSeed (.forsRoots tree keyPair) (Vector.flatten (Vector.ofFn fun i : Fin k =>
    let x := (indices k a md).get i
    let leaf := i.val * 2 ^ a + x
    let σ := sig.get ⟨i.val * (a + 1), by
      have := Nat.mul_le_mul_right (a + 1) (Nat.succ_le_of_lt i.2)
      rw [Nat.succ_mul] at this
      omega⟩
    (Fin.foldl a (fun (s : Nat × Vector UInt8 n) (j : Fin a) =>
        let auth := sig.get ⟨i.val * (a + 1) + (j.val + 1), by
          have := Nat.mul_le_mul_right (a + 1) (Nat.succ_le_of_lt i.2)
          rw [Nat.succ_mul] at this
          omega⟩
        if x / 2 ^ j.val % 2 = 0 then
          (s.1 / 2, H.h pkSeed
            (.forsTree tree keyPair (BitVec.ofNat 32 (j.val + 1)) (BitVec.ofNat 32 (s.1 / 2)))
            ((s.2 ++ auth).cast (Nat.two_mul n).symm))
        else
          ((s.1 - 1) / 2, H.h pkSeed
            (.forsTree tree keyPair (BitVec.ofNat 32 (j.val + 1)) (BitVec.ofNat 32 ((s.1 - 1) / 2)))
            ((auth ++ s.2).cast (Nat.two_mul n).symm)))
      (leaf, H.f pkSeed (.forsTree tree keyPair 0 (BitVec.ofNat 32 leaf)) σ)).2))

end FORS

end Cslib.Crypto.Signatures.SLHDSA
