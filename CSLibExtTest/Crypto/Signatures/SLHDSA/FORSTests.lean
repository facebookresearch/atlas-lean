/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.SLHDSA.FORS

/-!
# FORS tests

The FORS parameters `(k, a)` of the six parameter-set rows of FIPS 205, Table 2, satisfy
`FORS.ValidParams`, and the bound `k * 2 ^ a ≤ 2 ^ 32` is sharp. The index examples follow the
bit-by-bit reading of the message digest by hand, including indices that cross a byte boundary and
bits beyond the end of the digest, which read as `0`. A toy hash call set with one-byte blocks,
whose `F` and `H` mix in the tree height and tree index of their address, checks the layout of a
signature (each secret value followed by its authentication path) and that public-key
reconstruction from an honest signature gives the public key; it says nothing about security.
-/

namespace Cslib.Crypto.Signatures.SLHDSA

-- The six `(k, a)` pairs of FIPS 205, Table 2: `(14, 12)`, `(33, 6)`, `(17, 14)`, `(33, 8)`,
-- `(22, 14)` and `(35, 9)`.
example : FORS.ValidParams 14 12 ∧ FORS.ValidParams 33 6 ∧ FORS.ValidParams 17 14 ∧
    FORS.ValidParams 33 8 ∧ FORS.ValidParams 22 14 ∧ FORS.ValidParams 35 9 := by
  unfold FORS.ValidParams
  decide

-- The bound is sharp: one tree of height `32` fits the 32-bit tree index word, two do not.
example : FORS.ValidParams 1 32 ∧ ¬ FORS.ValidParams 2 32 := by
  unfold FORS.ValidParams
  decide

-- Indices of `4` bits, of `6` bits across a byte boundary, and of `12` bits.
example : FORS.indices 4 4 [0x12, 0x34] = #v[1, 2, 3, 4] := by decide
example : FORS.indices 2 6 [0xff, 0x00] = #v[63, 48] := by decide
example : FORS.indices 2 12 [0xab, 0xcd, 0xef] = #v[0xabc, 0xdef] := by decide

-- Bits beyond the end of the digest read as `0`.
example : FORS.indices 2 8 [0xff] = #v[255, 0] := by decide

-- The tree height and tree index of a FORS tree address, packed into one byte.
private def tag : Address 32 96 → UInt8
  | .forsTree _ _ h i => UInt8.ofNat (16 * h.toNat + i.toNat)
  | _ => 0

-- A toy hash call set on one-byte blocks: `F` adds one and the address tag, `H` and `T` read their
-- blocks as the digits of a base-3 number (`H` starting from the address tag), and `PRF` returns
-- the secret seed plus the tree index.
private def toy : AddressedHashes (Address 32 96) 1 1 where
  f _ a x := x.map (· + 1 + tag a)
  h _ a x := #v[x.toList.foldl (fun acc y => 3 * acc + y) (tag a)]
  t _ _ _ x := #v[x.toList.foldl (fun acc y => 3 * acc + y) 0]
  prf _ k a := match a with
    | .forsPRF _ _ i => k.map (· + UInt8.ofNat i.toNat)
    | _ => k
  prfMsg k _ _ := k
  hMsg r _ _ _ := r

-- With `k = 2` trees of height `a = 2`, the digest byte `0b1001_0000` has the indices `2` and `1`.
example : FORS.indices 2 2 [0x90] = #v[2, 1] := by decide

-- The signature of tree `0` is the secret value `sk 2`, then the authentication path
-- `N(2 ⊕ 1, 0) = N(3, 0)` and `N(⌊2 / 2⌋ ⊕ 1, 1) = N(0, 1)`; tree `1` starts with
-- `sk (4 + 1) = sk 5`.
example : (FORS.sign toy 2 2 [0x90] #v[7] #v[0] 0 3).toList =
    [FORS.sk toy #v[7] #v[0] 0 3 2, FORS.node toy #v[7] #v[0] 0 3 0 3,
      FORS.node toy #v[7] #v[0] 0 3 1 0, FORS.sk toy #v[7] #v[0] 0 3 5,
      FORS.node toy #v[7] #v[0] 0 3 0 4, FORS.node toy #v[7] #v[0] 0 3 1 3] := by
  decide +kernel

-- Public-key reconstruction from an honest signature gives the public key, and here not for
-- another digest.
example : FORS.pkFromSig toy 2 2 (FORS.sign toy 2 2 [0x90] #v[7] #v[0] 0 3) [0x90] #v[0] 0 3 =
    FORS.pkGen toy 2 2 #v[7] #v[0] 0 3 := by
  decide +kernel
example : FORS.pkFromSig toy 2 2 (FORS.sign toy 2 2 [0x90] #v[7] #v[0] 0 3) [0x60] #v[0] 0 3 ≠
    FORS.pkGen toy 2 2 #v[7] #v[0] 0 3 := by
  decide +kernel

end Cslib.Crypto.Signatures.SLHDSA
