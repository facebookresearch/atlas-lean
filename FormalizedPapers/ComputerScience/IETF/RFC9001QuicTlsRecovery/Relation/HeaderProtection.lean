/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Model.HeaderProtection

/-!
# Relation: header protection

mvfst applies header protection exactly as RFC 9001 §5.4.1 Figure 6 does, removes it the
same way from every 4-byte packet number range, and samples at `pn_offset + 4` (§5.4.2),
dropping packets too short for a sample. The source passes 16-byte masks and full ranges;
shorter lists are covered only as Lean totalizations.
-/

namespace Quic9002.Relation

open Quic9002.Mvfst

/-- `b &&& 0x80` is `0` or `0x80`. -/
theorem and_0x80 (b : UInt8) : b &&& 0x80 = 0 ∨ b &&& 0x80 = 0x80 := by
  by_cases h : b.toBitVec.getLsbD 7 = true
  · right
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and]
    have : i < 8 := hi
    rcases i with _|_|_|_|_|_|_|_|i <;> simp_all <;> omega
  · left
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and]
    have : i < 8 := hi
    rcases i with _|_|_|_|_|_|_|_|i <;> simp_all <;> omega

/-- mvfst's header form test is the spec's. -/
theorem isLongHeaderForm_eq (b : UInt8) : isLongHeaderForm b = Spec.isLongHeader b := by
  unfold isLongHeaderForm Spec.isLongHeader kHeaderFormMask
  rcases and_0x80 b with h | h <;> rw [h] <;> decide

/-- The first-byte bits mvfst masks are §5.4.1's: `0x0f` for long, `0x1f` for short headers. -/
theorem typeBitsMask_eq (b : UInt8) :
    (if isLongHeaderForm b then LongHeader.kTypeBitsMask else ShortHeader.kTypeBitsMask) =
      Spec.firstByteMaskBits b := by
  rw [isLongHeaderForm_eq]; rfl

/-- **Removal.** For every 4-byte packet number range, mvfst's receive path unmasks exactly
what Figure 6 (removal order) unmasks. -/
theorem removeHeaderProtection_eq (mask : List UInt8) (b : UInt8) (pn : List UInt8)
    (hpn : pn.length = 4) :
    removeHeaderProtection mask b pn = .ok (Spec.removeHeaderProtection mask b pn) := by
  have hm := typeBitsMask_eq b
  unfold removeHeaderProtection decipherHeader Spec.removeHeaderProtection
  simp only [kMaxPacketNumEncodingSize, hpn, ↓reduceIte]
  split <;> simp_all <;> rfl

/-- The receive path's `MVCHECK_EQ` aborts on any range that is not 4 bytes. Both callers
pass 4 bytes after checking that the packet holds them (`QuicReadCodec.cpp`). -/
theorem removeHeaderProtection_abort (mask : List UInt8) (b : UInt8) (pn : List UInt8)
    (hpn : pn.length ≠ 4) : removeHeaderProtection mask b pn = .error .checkFailed := by
  unfold removeHeaderProtection decipherHeader
  simp only [kMaxPacketNumEncodingSize, hpn, ↓reduceIte]
  split <;> rfl

/-- **Application.** mvfst's send path masks exactly what Figure 6 masks. -/
theorem applyHeaderProtection_eq (mask : List UInt8) (b : UInt8) (pn : List UInt8) :
    applyHeaderProtection mask b pn = Spec.applyHeaderProtection mask b pn := by
  have hm := typeBitsMask_eq b
  unfold applyHeaderProtection cipherHeader Spec.applyHeaderProtection
  split <;> simp_all <;> rfl

/-- mvfst removes the protection it applies, for every mask, first byte and 4-byte range. -/
theorem remove_apply (mask : List UInt8) (b : UInt8) (pn : List UInt8) (hpn : pn.length = 4) :
    removeHeaderProtection mask (applyHeaderProtection mask b pn).1
      (applyHeaderProtection mask b pn).2 = .ok (b, pn) := by
  rw [applyHeaderProtection_eq, removeHeaderProtection_eq _ _ _
    (by simp [Spec.applyHeaderProtection, xorPrefix_length, hpn]), Spec.remove_apply]

/-- **Long header sample.** Taken at `pn_offset + 4` within the packet, or the packet is
dropped when it cannot hold a complete sample. -/
theorem longHeaderSample_eq (packet : List UInt8) (pnOffset : Nat) :
    longHeaderSample packet pnOffset = Spec.sample packet pnOffset := by
  unfold longHeaderSample Spec.sample Spec.sampleOffset kMaxPacketNumEncodingSize
  dsimp only
  simp only [List.length_drop, List.drop_drop]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- **Short header sample.** `pn_offset = 1 + len(connection_id)`. -/
theorem shortHeaderSample_eq (data : List UInt8) (dstConnIdSize : Nat) :
    shortHeaderSample data dstConnIdSize = Spec.sample data (1 + dstConnIdSize) := by
  unfold shortHeaderSample Spec.sample Spec.sampleOffset kMaxPacketNumEncodingSize
  dsimp only
  repeat' split
  all_goals first | rfl | (exfalso; omega)

end Quic9002.Relation
