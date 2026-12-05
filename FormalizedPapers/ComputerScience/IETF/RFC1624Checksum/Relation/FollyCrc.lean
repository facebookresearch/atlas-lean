/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Crc
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Internet
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Model.FollyCrc

/-!
# folly's software CRC against the bit-serial register (RFC 3720 §12.1, RFC 1952 §8)

`crcSw_spec`: for every generator, input and starting register, folly's slice-by-4 path
computes exactly the bit-serial register. With the RFC presets this gives
`crc32cSw_spec` and `crc32TypeSw_spec`.
-/

namespace RfcCsum.Relation

open RfcCsum.CRC RfcCsum.Spec RfcCsum.Folly

theorem tableBit_toNat (P c : UInt32) : (tableBit P c).toNat = crcBit P.toNat c.toNat := by
  have hand : (c &&& 1).toNat = c.toNat % 2 := by
    rw [UInt32.toNat_and]; simp [Nat.and_one_is_mod]
  have hsh : (c >>> 1).toNat = c.toNat / 2 := by
    rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  unfold tableBit crcBit
  by_cases h : c.toNat % 2 = 1
  · have h' : ¬ (c &&& 1 = 0) := by
      intro h'; have := congrArg UInt32.toNat h'; rw [hand] at this; simp at this; omega
    rw [ite_eq_right h', ite_eq_left h, UInt32.toNat_xor, hsh]
  · have h' : c &&& 1 = 0 := by
      apply UInt32.toNat_inj.mp; rw [hand]; simp; omega
    rw [ite_eq_left h', ite_eq_right h, hsh]

theorem tableBits_toNat (P c : UInt32) (n : Nat) :
    (tableBits P n c).toNat = crcBits P.toNat n c.toNat := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [tableBits, crcBits, ih, tableBit_toNat]

theorem entry0_toNat (P : UInt32) (i : Nat) (hi : i < 256) :
    (entry0 P i).toNat = crcBits P.toNat 8 i := by
  rw [entry0, tableBits_toNat]
  congr 1
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  omega

theorem and_ff_toNat (v : UInt32) : (v &&& 0xFF).toNat = v.toNat % 256 := by
  rw [UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem shr_toNat (v : UInt32) (k : Nat) (hk : k < 32) :
    (v >>> k.toUInt32).toNat = v.toNat / 2 ^ k := by
  rw [UInt32.toNat_shiftRight]
  simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  congr 2
  omega

theorem entry_toNat (P : UInt32) (k i : Nat) (hi : i < 256) :
    (entry P k i).toNat = crcBits P.toNat (8 * (k + 1)) i := by
  induction k with
  | zero => simp only [entry]; rw [entry0_toNat P i hi]
  | succ k ih =>
    simp only [entry]
    rw [UInt32.toNat_xor, entry0_toNat _ _ (by rw [and_ff_toNat]; omega), and_ff_toNat, ih]
    rw [show (entry P k i >>> 8).toNat = (entry P k i).toNat / 2 ^ 8 from
      shr_toNat _ 8 (by omega), ih]
    rw [Nat.xor_comm, show (256 : Nat) = 2 ^ 8 by rfl, ← crcBits_split, crcBits_add,
      show 8 * (k + 1 + 1) = 8 * (k + 1) + 8 by omega]

theorem xor_lt_256 (b c : Nat) (hb : b < 256) (hc : c < 256) : b ^^^ c < 256 :=
  Nat.xor_lt_two_pow (n := 8) hb hc

theorem xor_div_256 (c b : Nat) (hb : b < 256) : (c ^^^ b) / 256 = c / 256 := by
  have := @Nat.shiftRight_xor_distrib 8 c b
  simp only [Nat.shiftRight_eq_div_pow] at this
  rw [show (256 : Nat) = 2 ^ 8 by rfl, this, show b / 2 ^ 8 = 0 from Nat.div_eq_of_lt hb,
    Nat.xor_zero]

theorem byteStep_toNat (P c : UInt32) (b : UInt8) :
    (byteStep P c b).toNat = crcByte P.toNat c.toNat b := by
  have hb := b.toNat_lt
  unfold byteStep crcByte
  rw [UInt32.toNat_xor, entry_toNat _ _ _ (by rw [and_ff_toNat]; omega), and_ff_toNat,
    UInt32.toNat_xor, UInt8.toNat_toUInt32,
    show (c >>> 8).toNat = c.toNat / 2 ^ 8 from shr_toNat _ 8 (by omega)]
  rw [crcBits_split P.toNat 8 (c.toNat ^^^ b.toNat), show (2 : Nat) ^ 8 = 256 by rfl,
    xor_div_256 _ _ hb]

theorem foldl_byteStep (P : UInt32) (bs : List UInt8) (c : UInt32) :
    (bs.foldl (byteStep P) c).toNat = crcReg P.toNat c.toNat bs := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, crcReg] at ih ⊢
    rw [ih, byteStep_toNat]

theorem toUInt8_shr_toNat (c : UInt32) (k : Nat) (hk : k < 32) :
    (c >>> k.toUInt32).toUInt8.toNat = c.toNat / 2 ^ k % 256 := by
  rw [UInt32.toNat_toUInt8, shr_toNat c k hk]

/-- **folly `crc_sw`.** For every generator `P`, input and starting register, the
slice-by-4 software path computes the bit-serial register. -/
theorem crcSw_spec (P : UInt32) (data : List UInt8) (c : UInt32) :
    (crcSw P data c).toNat = crcReg P.toNat c.toNat data := by
  induction data, c using crcSw.induct P with
  | case1 b0 b1 b2 b3 rest crc x0 x1 x2 x3 ih =>
    rw [crcSw, ih]
    simp only [crcReg, List.foldl_cons]
    congr 1
    have hc := crc.toNat_lt
    have hlt : ∀ (b : UInt8) (v : Nat), v < 256 → b.toNat ^^^ v < 256 :=
      fun b v hv => xor_lt_256 _ _ b.toNat_lt hv
    have hx0 : (b0 ^^^ crc.toUInt8).toNat = b0.toNat ^^^ crc.toNat % 256 := by
      rw [UInt8.toNat_xor, UInt32.toNat_toUInt8]
    have hx1 : (b1 ^^^ (crc >>> 8).toUInt8).toNat = b1.toNat ^^^ crc.toNat / 256 % 256 := by
      rw [UInt8.toNat_xor, show (8 : UInt32) = (8 : Nat).toUInt32 from rfl,
        toUInt8_shr_toNat _ _ (by omega)]
    have hx2 : (b2 ^^^ (crc >>> 16).toUInt8).toNat = b2.toNat ^^^ crc.toNat / 65536 % 256 := by
      rw [UInt8.toNat_xor, show (16 : UInt32) = (16 : Nat).toUInt32 from rfl,
        toUInt8_shr_toNat _ _ (by omega)]
    have hx3 : (b3 ^^^ (crc >>> 24).toUInt8).toNat =
        b3.toNat ^^^ crc.toNat / 16777216 % 256 := by
      rw [UInt8.toNat_xor, show (24 : UInt32) = (24 : Nat).toUInt32 from rfl,
        toUInt8_shr_toNat _ _ (by omega)]
    simp only [UInt32.toNat_xor]
    rw [entry_toNat _ _ _ (by rw [hx0]; exact hlt _ _ (by omega)),
      entry_toNat _ _ _ (by rw [hx1]; exact hlt _ _ (by omega)),
      entry_toNat _ _ _ (by rw [hx2]; exact hlt _ _ (by omega)),
      entry_toNat _ _ _ (by rw [hx3]; exact hlt _ _ (by omega)),
      hx0, hx1, hx2, hx3, ← slice4_eq_crcByte4 P.toNat crc.toNat hc]
  | case2 rest crc hne =>
    rw [crcSw.eq_2 P rest crc hne, foldl_byteStep]

/-- **CRC-32C (RFC 3720 §12.1).** With the preset `~0U`, the complement of `crc32c_sw`'s raw
register, which callers apply, is the CRC-32C of the input. -/
theorem crc32cSw_spec (data : List UInt8) :
    (~~~(crc32cSw data 0xFFFFFFFF)).toNat = crc32c data := by
  have hlt := crcReg_lt (w := 32) (P := poly32C) (c := 0xFFFFFFFF) (by decide) (by decide) data
  rw [u32_not_toNat, crc32cSw, crcSw_spec]
  unfold crc32c
  have e1 : (0x82F63B78 : UInt32).toNat = poly32C := rfl
  have e2 : (0xFFFFFFFF : UInt32).toNat = 0xFFFFFFFF := rfl
  rw [e1, e2]

/-- **CRC-32 (RFC 1952 §8).** `crc32_type` with the preset `~0U` over the software path
is the RFC 1952 CRC-32. -/
theorem crc32TypeSw_spec (data : List UInt8) :
    (crc32TypeSw data 0xFFFFFFFF).toNat = crc32 data := by
  have hlt := crcReg_lt (w := 32) (P := poly32) (c := 0xFFFFFFFF) (by decide) (by decide) data
  rw [crc32TypeSw, u32_not_toNat, crc32Sw, crcSw_spec]
  unfold crc32
  have e1 : (0xEDB88320 : UInt32).toNat = poly32 := rfl
  have e2 : (0xFFFFFFFF : UInt32).toNat = 0xFFFFFFFF := rfl
  rw [e1, e2]

end RfcCsum.Relation
