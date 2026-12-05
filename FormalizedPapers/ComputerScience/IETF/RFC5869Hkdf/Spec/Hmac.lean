/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Hash

/-!
# RFC 2104 HMAC

`H(K XOR opad, H(K XOR ipad, text))` with the key padded with zeros to `B` octets and keys
longer than `B` hashed first (§2 steps 1-7, §3).
-/

namespace Hkdf.Spec

/-- `ipad`: the octet 0x36 repeated `B` times (§2). -/
def ipad (B : Nat) : Bytes := List.replicate B 0x36

/-- `opad`: the octet 0x5C repeated `B` times (§2). -/
def opad (B : Nat) : Bytes := List.replicate B 0x5c

/-- Step (1) with §3: a key longer than `B` is replaced by `H(K)`, then zeros are appended
to reach `B` octets. -/
def blockKey (h : HashFn) (k : Bytes) : Bytes :=
  let k' := if h.B < k.length then h.H k else k
  k' ++ zeros (h.B - k'.length)

/-- RFC 2104 §2: `H(K XOR opad, H(K XOR ipad, text))`, over a black-box hash of octet strings and
with §3's key preprocessing. CSLibExt's `Cslib.Crypto.HMAC.hmac` is the one-block-key construction
over a compression function on bit vectors, the object of its forgery game; it has neither octet
strings nor key hashing, so it does not replace this definition. -/
def hmac (h : HashFn) (k text : Bytes) : Bytes :=
  let k0 := blockKey h k
  h.H (xorBytes k0 (opad h.B) ++ h.H (xorBytes k0 (ipad h.B) ++ text))

theorem length_blockKey {h : HashFn} (hw : h.WF) (k : Bytes) : (blockKey h k).length = h.B := by
  by_cases hk : h.B < k.length
  · simp only [blockKey, hk, ↓reduceIte, List.length_append, length_zeros, hw.len]
    have := hw.le
    omega
  · simp only [blockKey, hk, ↓reduceIte, List.length_append, length_zeros]
    omega

theorem length_hmac {h : HashFn} (hw : h.WF) (k t : Bytes) : (hmac h k t).length = h.L :=
  hw.len _

/-- A key of at most `B` zero octets pads to the same block as the empty key. -/
theorem blockKey_zeros {h : HashFn} {n : Nat} (hn : n ≤ h.B) : blockKey h (zeros n) = zeros h.B := by
  have hlt : ¬ h.B < n := by omega
  simp only [blockKey, length_zeros, hlt, ↓reduceIte, zeros_append_zeros]
  congr 1
  omega

theorem blockKey_nil (h : HashFn) : blockKey h [] = zeros h.B := by
  simpa [zeros] using blockKey_zeros (h := h) (n := 0) (Nat.zero_le _)

/-- HMAC with a key of `n ≤ B` zero octets equals HMAC with the empty key. With `n = HashLen`
this makes RFC 5869's "salt not provided" and a zero-length salt the same Extract. -/
theorem hmac_zeros_eq_nil {h : HashFn} {n : Nat} (hn : n ≤ h.B) (t : Bytes) :
    hmac h (zeros n) t = hmac h [] t := by
  simp only [hmac, blockKey_zeros hn, blockKey_nil]

/-- §2/§3: a key longer than `B` behaves as its hash. -/
theorem hmac_long_key {h : HashFn} (hw : h.WF) {k : Bytes} (hk : h.B < k.length) (t : Bytes) :
    hmac h k t = hmac h (h.H k) t := by
  have hle : ¬ h.B < (h.H k).length := by rw [hw.len]; have := hw.le; omega
  simp only [hmac, blockKey, hk, hle, ↓reduceIte]

end Hkdf.Spec
