/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.SLHDSA.WOTSPlus

/-!
# WOTS+ tests

The parameter values are those FIPS 205 §5 gives for `lg w = 4`: `len₁ = 2n`, `len₂ = 3` and
`len = 2n + 3` for `n = 16, 24, 32`. The digit examples follow Algorithm 4 by hand, and the
16-byte zero message has the checksum `32 · 15 = 0x1e0`, which footnote 11's two-byte encoding
shifts to `0x1e00`, giving the checksum digits `1, 14, 0`. A toy hash call set with one-byte
blocks, whose `F` adds one to the byte, checks the chain function and that an honest signature
verifies, and a signature fails for another message there; it says nothing about security.
-/

namespace Cslib.Crypto.Signatures.SLHDSA

-- The standardized parameter sets of FIPS 205 all use `lg w = 4`.
example : [WOTS.len₁ 16 4, WOTS.len₂ 16 4, WOTS.len 16 4] = [32, 3, 35] := by decide
example : [WOTS.len₁ 24 4, WOTS.len₂ 24 4, WOTS.len 24 4] = [48, 3, 51] := by decide
example : [WOTS.len₁ 32 4, WOTS.len₂ 32 4, WOTS.len 32 4] = [64, 3, 67] := by decide

-- Hexadecimal digits, and 6-bit digits that cross a byte boundary.
example : base2b [0x12, 0x34] 4 4 = [1, 2, 3, 4] := by decide
example : base2b [0xff, 0x00] 6 2 = [63, 48] := by decide

-- The 16-byte zero message: 32 zero digits, then the checksum digits of `0x1e0`.
example : WOTS.digits 4 (Vector.replicate 16 (0 : UInt8)) =
    List.replicate 32 0 ++ [1, 14, 0] := by
  simp only [WOTS.digits, bytesBE_eq]
  decide

-- The 16-byte message of `0xff` bytes: all digits `15`, and a zero checksum.
example : WOTS.digits 4 (Vector.replicate 16 (0xff : UInt8)) =
    List.replicate 32 15 ++ [0, 0, 0] := by
  simp only [WOTS.digits, bytesBE_eq]
  decide

-- A toy hash call set on one-byte blocks: `F` adds one, `T` reads its blocks as the digits of
-- a base-3 number, and `PRF` returns the secret seed plus the chain address word.
private def toy : AddressedHashes (Address 32 96) 1 1 where
  f _ _ x := x.map (· + 1)
  h _ _ x := #v[x.toList.foldl (fun acc y => 3 * acc + y) 0]
  t _ _ _ x := #v[x.toList.foldl (fun acc y => 3 * acc + y) 0]
  prf _ k a := match a with
    | .wotsPRF _ _ _ c => k.map (· + UInt8.ofNat c.toNat)
    | _ => k
  prfMsg k _ _ := k
  hMsg r _ _ _ := r

-- With `F` adding one, a chain of `s` steps adds `s`, and two runs compose.
example : WOTS.chain toy #v[0] 0 0 0 0 #v[5] 2 3 = #v[8] := by decide +kernel
example : WOTS.chain toy #v[0] 0 0 0 0 (WOTS.chain toy #v[0] 0 0 0 0 #v[5] 2 3) 5 4 =
    WOTS.chain toy #v[0] 0 0 0 0 #v[5] 2 7 :=
  WOTS.chain_add toy #v[0] 0 0 0 0 #v[5] 2 3 4

-- With one-byte messages and `lg w = 4` there are four chains: two message digits and two
-- checksum digits. The digits of `0x2a` are `2, 10`, with the checksum `13 + 5 = 18 = 0x12`.
example : WOTS.len 1 4 = 4 := by decide
example : WOTS.digits 4 #v[(0x2a : UInt8)] = [2, 10, 1, 2] := by
  simp only [WOTS.digits, bytesBE_eq]
  decide

-- An honest signature verifies against the public key, and here not for another message.
example : WOTS.verify toy 4 (WOTS.pkGen toy 4 #v[7] #v[0] 0 0 3)
    (WOTS.sign toy 4 #v[0x2a] #v[7] #v[0] 0 0 3) #v[0x2a] #v[0] 0 0 3 = true := by
  simp only [WOTS.verify, WOTS.pkFromSig, WOTS.pkGen, WOTS.sign, WOTS.digits, bytesBE_eq]
  decide +kernel
example : WOTS.verify toy 4 (WOTS.pkGen toy 4 #v[7] #v[0] 0 0 3)
    (WOTS.sign toy 4 #v[0x2a] #v[7] #v[0] 0 0 3) #v[0x2b] #v[0] 0 0 3 = false := by
  simp only [WOTS.verify, WOTS.pkFromSig, WOTS.pkGen, WOTS.sign, WOTS.digits, bytesBE_eq]
  decide +kernel

end Cslib.Crypto.Signatures.SLHDSA
