/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.Nat.Digits
public import CSLibExt.Crypto.Hash.MerkleDamgard
public import CSLibExt.Crypto.Framework.Games
public import Mathlib.Data.Vector.Defs

/-!
# HMAC and MGF1 over bytes

HMAC (RFC 2104, Section 2) of a hash function `H` on byte strings with block size `B` bytes and a
key `K`: a key longer than `B` is first hashed, then the key is zero-padded to `B` bytes, and

  `HMAC(K, m) = H((K₀ ⊕ opad) ‖ H((K₀ ⊕ ipad) ‖ m))`,

with `ipad = 0x36` and `opad = 0x5c` repeated `B` times. MGF1 (RFC 8017, Appendix B.2.1) is the
related mask generation function `MGF1(z, ℓ) = (H(z ‖ ⟨0⟩) ‖ H(z ‖ ⟨1⟩) ‖ ⋯)[0, ℓ)`, whose counters
`⟨i⟩` are four-byte big-endian integers.

## Main definitions

* `normalizeKey`, `tag`, `counter4`, `mgf1`: the key preparation of RFC 2104, HMAC, the counter
  encoding of MGF1 and MGF1, each for an arbitrary hash function `H` on byte strings.
* `hmacAndMGF1`: HMAC as a MAC scheme and MGF1, for the length-strengthened Merkle–Damgård hash
  of `CSLibExt.Crypto.Hash.MerkleDamgard`.

## Main results

* `length_normalizeKey`, `length_tag`, `length_mgf1`, `length_counter4`: lengths of the key, the
  tag, the mask and the counter.
* `hmacAndMGF1_correct`: honest tags verify.

## References

* H. Krawczyk, M. Bellare and R. Canetti, "HMAC: Keyed-Hashing for Message Authentication",
  RFC 2104 (1997), Section 2.
* K. Moriarty, B. Kaliski, J. Jonsson and A. Rusch, "PKCS #1: RSA Cryptography Specifications
  Version 2.2", RFC 8017 (2016), Appendix B.2.1.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023).
-/

@[expose] public section

namespace Cslib.Crypto.HMACBytes

/-- Hash a key longer than the block size `B`, then append zero bytes up to length `B` when the
resulting key is shorter than `B`; otherwise return it unchanged. -/
def normalizeKey (H : List UInt8 → List UInt8) (B : ℕ) (K : List UInt8) : List UInt8 :=
  let k := if B < K.length then H K else K
  k ++ List.replicate (B - k.length) 0

/-- HMAC with the inner pad `0x36` and outer pad `0x5c`, each repeated `B` times. The prepared key
`normalizeKey H B K` has `B` bytes when a hashed key fits in a block, that is when the digest has
at most `B` bytes (`length_normalizeKey`). -/
def tag (H : List UInt8 → List UInt8) (B : ℕ) (K m : List UInt8) : List UInt8 :=
  let k := normalizeKey H B K
  H (List.zipWith UInt8.xor k (List.replicate B 0x5c) ++
    H (List.zipWith UInt8.xor k (List.replicate B 0x36) ++ m))

/-- The four-byte, big-endian encoding of a counter below `2^32`. -/
def counter4 (i : ℕ) : List UInt8 :=
  (Nat.toFinDigitsFixed i 256 4).map fun b => UInt8.ofNat b.val

/-- The mask generation function MGF1: the first `ℓ` bytes of
`H (z ++ counter4 0) ++ H (z ++ counter4 1) ++ ...`, where `d` is the digest size of `H`
(the `⌈ℓ / d⌉` first blocks are computed). RFC 8017 requires `ℓ ≤ 2^32 * d`; beyond that bound
`counter4` wraps around modulo `2^32`. -/
def mgf1 (H : List UInt8 → List UInt8) (d : ℕ) (z : List UInt8) (ℓ : ℕ) : List UInt8 :=
  ((List.range ((ℓ + d - 1) / d)).flatMap fun i => H (z ++ counter4 i)).take ℓ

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
noncomputable def hmacAndMGF1 (B d : ℕ) (_hd : 0 < d) (_hdB : d ≤ B)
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
        ((List.range ((ℓ + d - 1) / d)).flatMap fun i => H (z ++ counter4 i)).take ℓ } :=
  let H : List UInt8 → List UInt8 :=
    fun m => (MerkleDamgard.hash compress iv lenBlock (toBlocks m)).toList
  ⟨(⟨gen, fun K m => PMF.pure (tag H B K m), fun K m t => decide (t = tag H B K m)⟩,
      fun z ℓ _ => mgf1 H d z ℓ),
    rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### Lengths and correctness -/

/-- The counter of MGF1 has four bytes. -/
@[simp]
theorem length_counter4 (i : ℕ) : (counter4 i).length = 4 := by
  simp [counter4]

/-- The prepared key has exactly `B` bytes when a hashed key fits in a block. -/
theorem length_normalizeKey (H : List UInt8 → List UInt8) (B : ℕ) (K : List UInt8)
    (hH : B < K.length → (H K).length ≤ B) : (normalizeKey H B K).length = B := by
  unfold normalizeKey
  by_cases h : B < K.length
  · have := hH h
    simp only [h, ↓reduceIte, List.length_append, List.length_replicate]
    omega
  · simp only [h, ↓reduceIte, List.length_append, List.length_replicate]
    omega

/-- The HMAC of a hash with `d`-byte digests has `d` bytes. -/
theorem length_tag (H : List UInt8 → List UInt8) (B d : ℕ) (hH : ∀ m, (H m).length = d)
    (K m : List UInt8) : (tag H B K m).length = d := by
  unfold tag
  exact hH _

/-- MGF1 returns exactly `ℓ` bytes, for a hash with `d`-byte digests. -/
theorem length_mgf1 (H : List UInt8 → List UInt8) (d : ℕ) (hd : 0 < d)
    (hH : ∀ m, (H m).length = d) (z : List UInt8) (ℓ : ℕ) : (mgf1 H d z ℓ).length = ℓ := by
  unfold mgf1
  have hlen : ((List.range ((ℓ + d - 1) / d)).flatMap fun i => H (z ++ counter4 i)).length =
      (ℓ + d - 1) / d * d := by
    simp [List.length_flatMap, hH]
  rw [List.length_take, hlen]
  have h1 := Nat.div_add_mod (ℓ + d - 1) d
  have h2 := Nat.mod_lt (ℓ + d - 1) hd
  rw [Nat.mul_comm] at hlen
  exact min_eq_left (by rw [Nat.mul_comm]; omega)

/-- **Correctness** of the MAC `hmacAndMGF1`: an honest tag verifies. -/
theorem hmacAndMGF1_correct (B d : ℕ) (hd : 0 < d) (hdB : d ≤ B)
    (compress : List.Vector UInt8 d × List.Vector UInt8 B → List.Vector UInt8 d)
    (iv : List.Vector UInt8 d) (lenBlock : ℕ → List.Vector UInt8 B)
    (toBlocks : List UInt8 → List (List.Vector UInt8 B)) (gen : PMF (List UInt8)) :
    (hmacAndMGF1 B d hd hdB compress iv lenBlock toBlocks gen).1.1.Correct := by
  obtain ⟨-, htag, hver, -⟩ := (hmacAndMGF1 B d hd hdB compress iv lenBlock toBlocks gen).2
  intro k _ m t ht
  rw [hver]
  rw [htag, PMF.support_pure, Set.mem_singleton_iff] at ht
  simp [ht]

end Cslib.Crypto.HMACBytes
