/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Batteries.Data.Nat.Digits
public import CSLibExt.Crypto.Hash.MerkleDamgard
public import CSLibExt.Crypto.Framework.Games
public import Mathlib.Data.Vector.Defs

@[expose] public section

namespace Cslib.Crypto.HMACBytes

/-- Hash a key longer than the block size `B`, then append zero bytes up to length `B` when the
resulting key is shorter than `B`; otherwise return it unchanged. -/
def normalizeKey (H : List UInt8 → List UInt8) (B : ℕ) (K : List UInt8) : List UInt8 :=
  let k := if B < K.length then H K else K
  k ++ List.replicate (B - k.length) 0

/-- HMAC with the inner pad `0x36` and outer pad `0x5c`, each repeated `B` times. -/
def tag (H : List UInt8 → List UInt8) (B : ℕ) (K m : List UInt8) : List UInt8 :=
  let k := normalizeKey H B K
  H (List.zipWith UInt8.xor k (List.replicate B 0x5c) ++
    H (List.zipWith UInt8.xor k (List.replicate B 0x36) ++ m))

/-- The four-byte, big-endian encoding of a counter below `2^32`. -/
def counter4 (i : ℕ) : List UInt8 :=
  (Nat.toFinDigitsFixed i 256 4).map fun b => UInt8.ofNat b.val

/-- **HMAC and its related mask generation function MGF1.** For an iterated hash with
block size `B` bytes and digest size `d` bytes, HMAC hashes keys longer than `B`, zero-pads
the resulting key to `B` bytes, and computes
`H ((K₀ xor opad) ++ H ((K₀ xor ipad) ++ m))`, with `ipad = 0x36^B` and `opad = 0x5c^B`.
Tagging is deterministic and verification recomputes the full tag. MGF1 returns the first
`ℓ` bytes of `H (z ++ counter4 0) ++ H (z ++ counter4 1) ++ ...`.

The byte hash `H` is explicitly the existing length-strengthened Merkle–Damgård hash:
`toBlocks` supplies the chosen hash's byte padding and block parsing, and its chaining
states are `d`-byte digests. The assumptions `0 < d` and `d ≤ B` ensure a nonempty digest
and that a hashed key fits in a block, as required by the HMAC construction. MGF1 uses
four-byte big-endian counters and the standard domain `ℓ ≤ 2^32 * d`.

Sources: H. Krawczyk, M. Bellare and R. Canetti, RFC 2104 (1997), Section 2;
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023).
The MGF1 counter convention and length bound are specified in RFC 8017 (2016),
Appendix B.2.1. -/
def_wanted hmacAndMGF1 (B d : ℕ) (hd : 0 < d) (hdB : d ≤ B)
    (compress : List.Vector UInt8 d × List.Vector UInt8 B → List.Vector UInt8 d)
    (iv : List.Vector UInt8 d) (lenBlock : ℕ → List.Vector UInt8 B)
    (toBlocks : List UInt8 → List (List.Vector UInt8 B)) (gen : PMF (List UInt8)) :
    { p : Framework.MACScheme (List UInt8) (List UInt8) (List UInt8) ×
        (List UInt8 → (ℓ : ℕ) → ℓ ≤ 2 ^ 32 * d → List UInt8) //
      let H := fun m => (MerkleDamgard.hash compress iv lenBlock (toBlocks m)).toList
      p.1.gen = gen ∧
      (∀ K m, p.1.tag K m = PMF.pure (tag H B K m)) ∧
      (∀ K m t, p.1.verify K m t = decide (t = tag H B K m)) ∧
      ∀ z ℓ hℓ, p.2 z ℓ hℓ =
        ((List.range ((ℓ + d - 1) / d)).flatMap fun i => H (z ++ counter4 i)).take ℓ }

end Cslib.Crypto.HMACBytes

end
