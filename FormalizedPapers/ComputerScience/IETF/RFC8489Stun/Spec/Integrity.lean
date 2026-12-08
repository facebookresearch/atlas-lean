/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8489Stun.Spec.Message
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Crc

/-!
# RFC 8489 §14.5-14.8: MESSAGE-INTEGRITY, MESSAGE-INTEGRITY-SHA256, FINGERPRINT, ERROR-CODE

HMAC-SHA1 and HMAC-SHA256 are parameters (`mac key text`): the theorems hold for every
function, so they state structure (which octets are authenticated), not cryptographic
strength. CRC-32 is computed with `RfcCsum.Spec.crc32` of the `RFC1624Checksum` development;
the RFC 5769 examples check it.
-/

namespace Stun

/-! ## CRC-32 of ITU V.42 (RFC 1952 §8: reflected polynomial 0xEDB88320)

The CRC is `RfcCsum.Spec.crc32`, the reflected register with polynomial 0xEDB88320, preset and
final complement 0xFFFFFFFF. -/

/-- CRC-32 (ITU V.42) of an octet string, as a `UInt32`: `RfcCsum.Spec.crc32`, which is below
2^32, so the conversion loses nothing (`crc32_toNat`). -/
def crc32 (l : Bytes) : UInt32 := UInt32.ofNat (RfcCsum.Spec.crc32 l)

/-- `crc32` is `RfcCsum.Spec.crc32`. -/
theorem crc32_toNat (l : Bytes) : (crc32 l).toNat = RfcCsum.Spec.crc32 l :=
  UInt32.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))

/-- §14.7: the FINGERPRINT value for the message octets `pre` that precede it. -/
def fingerprintOf (pre : Bytes) : Nat := (crc32 pre ^^^ 0x5354554e).toNat

/-! ## Length adjustment -/

/-- The message with its Length field (octets 2-3) replaced. -/
def withLength (msg : Bytes) (len : Nat) : Bytes := msg.take 2 ++ enc16 len ++ msg.drop 4

/-- §14.5/§14.6: HMAC input for an integrity attribute at offset `off` with `vlen` value
octets: the message before the attribute, Length adjusted to end at the attribute.
Callers pass `off ≥ 20` (attributes start after the header) and a `vlen` that is a multiple
of 4 (20, or a length `miSha256LengthOk` accepts), so no padding follows the value. -/
def integrityText (msg : Bytes) (off vlen : Nat) : Bytes :=
  withLength (msg.take off) (off + 4 + vlen - 20)

/-- The first attribute of type `t` and its offset in the message (attributes start
at 20). -/
def findAttr (t : Nat) : Nat → List Attr → Option (Nat × Attr)
  | _, [] => none
  | off, a :: as => if a.type = t then some (off, a) else findAttr t (off + attrSize a) as

/-- §14.5 on receive, for a message `msg` whose attributes are `as`: the first
MESSAGE-INTEGRITY has 20 octets equal to the HMAC-SHA1 of its adjusted input. -/
def miValid (mac : Bytes → Bytes → Bytes) (key msg : Bytes) (as : List Attr) : Bool :=
  match findAttr 0x0008 20 as with
  | none => false
  | some (off, a) => decide (a.value.length = 20) && decide (a.value = mac key (integrityText msg off 20))

/-- §14.6: 32 octets unless the STUN usage allows truncation (`some k`); then at least
16 octets, or the usage's longer minimum `k`, up to 32, in multiples of 4. -/
def miSha256LengthOk (usageMin : Option Nat) (n : Nat) : Bool :=
  match usageMin with
  | none => decide (n = 32)
  | some k => decide (max 16 k ≤ n) && decide (n ≤ 32) && decide (n % 4 = 0)

/-- §14.6 on receive: the value is the leading octets of HMAC-SHA256. -/
def miSha256Valid (usageMin : Option Nat) (mac : Bytes → Bytes → Bytes) (key msg : Bytes)
    (as : List Attr) : Bool :=
  match findAttr 0x001C 20 as with
  | none => false
  | some (off, a) =>
    miSha256LengthOk usageMin a.value.length &&
      decide (a.value = (mac key (integrityText msg off a.value.length)).take a.value.length)

/-- `processedAttrs` once it is known whether the attributes contain a MESSAGE-INTEGRITY
(`hasMI`). -/
def processedAttrsAux (hasMI : Bool) : List Attr → List Attr
  | [] => []
  | a :: as =>
    if a.type = 0x0008 then a :: as.filter (fun b => b.type = 0x001C || b.type = 0x8028)
    else if (decide (a.type = 0x001C) && !hasMI) = true then
      a :: as.filter (fun b => b.type = 0x8028)
    else a :: processedAttrsAux hasMI as

/-- §9: agents ignore every attribute after MESSAGE-INTEGRITY except
MESSAGE-INTEGRITY-SHA256 and FINGERPRINT, and every attribute after
MESSAGE-INTEGRITY-SHA256 except FINGERPRINT when MESSAGE-INTEGRITY is absent. These are the
RFC's only rules on the order of the two integrity attributes: §14.5 and §14.6 define each
HMAC over the octets before its own attribute, and §14.5 mentions MESSAGE-INTEGRITY-SHA256
appearing after MESSAGE-INTEGRITY only as an example. So when MESSAGE-INTEGRITY-SHA256 comes
first and MESSAGE-INTEGRITY is present, nothing before MESSAGE-INTEGRITY is ignored
(`sha256_before_integrity`).

Complexity: the pass stops at the first MESSAGE-INTEGRITY, so before it "a
MESSAGE-INTEGRITY follows" means "the list has one"; that is checked once for the whole
list, and the pass is linear. `processedAttrs_cons` restates it attribute by attribute. -/
def processedAttrs (as : List Attr) : List Attr :=
  processedAttrsAux (as.any fun b => decide (b.type = 0x0008)) as

/-- §14.7 on receive: FINGERPRINT is the last attribute and occurs once, with 4 octets
equal to the CRC of the message before it (Length counting FINGERPRINT). `msg` is the
message as its Length field delimits it (header plus Length octets), not a longer
datagram. -/
def fingerprintValid (msg : Bytes) (as : List Attr) : Bool :=
  match as.reverse with
  | [] => false
  | a :: rest =>
    decide (a.type = 0x8028) && rest.all (fun b => decide (b.type ≠ 0x8028)) &&
      decide (a.value.length = 4) && decide (be a.value = fingerprintOf (msg.take (msg.length - 8)))

/-! ## Sending -/

/-- §14.5 on send, for a message `m` (header and attributes): Length counts the new
attribute, the HMAC covers `m` with that Length, and the attribute is appended. `mac` is
HMAC-SHA1, 20 octets; `appendIntegrity_length` shows the declared Length is right under
that premise. -/
def appendIntegrity (mac : Bytes → Bytes → Bytes) (key m : Bytes) : Bytes :=
  withLength m (m.length - 20 + 24) ++
    encodeAttr ⟨0x0008, mac key (withLength m (m.length - 20 + 24))⟩

/-- §14.7 on send: Length counts FINGERPRINT before the CRC is computed. -/
def appendFingerprint (m : Bytes) : Bytes :=
  withLength m (m.length - 20 + 8) ++
    encodeAttr ⟨0x8028, enc32 (fingerprintOf (withLength m (m.length - 20 + 8)))⟩

/-! ## ERROR-CODE (§14.8) -/

/-- On receive: the class is the low 3 bits of octet 2 (the 21 Reserved bits are
ignored, "Receivers MUST ignore these bits"), the number is octet 3, and the rest is the
reason phrase. -/
def decodeErrorCode : Bytes → Option (Nat × Bytes)
  | _ :: _ :: c :: n :: reason => some ((c.toNat % 8) * 100 + n.toNat, reason)
  | _ => none

/-- Sender constraints: class 3-6, number 0-99, fewer than 128 characters (at most 509
octets) of reason phrase. Only the octet bound is checked: UTF-8 validity and the
character count are not modeled. -/
def errorCodeSendable : Bytes → Bool
  | _ :: _ :: c :: n :: reason =>
    decide (3 ≤ c.toNat % 8) && decide (c.toNat % 8 ≤ 6) && decide (n.toNat ≤ 99) &&
      decide (reason.length ≤ 509)
  | _ => false

/-- A compliant receiver parses reason phrases of up to 763 octets. -/
def errorCodeMustParse (v : Bytes) : Bool := decide (4 ≤ v.length) && decide (v.length ≤ 767)

/-! ## Theorems -/

theorem withLength_cons4 (a b c d : UInt8) (rest : Bytes) (len : Nat) :
    withLength (a :: b :: c :: d :: rest) len =
      a :: b :: UInt8.ofNat (len / 256) :: UInt8.ofNat len :: rest := by
  simp [withLength, enc16]

theorem exists_cons4 (msg : Bytes) (h : 4 ≤ msg.length) :
    ∃ a b c d rest, msg = a :: b :: c :: d :: rest := by
  match msg, h with
  | a :: b :: c :: d :: rest, _ => exact ⟨a, b, c, d, rest, rfl⟩

theorem length_withLength (msg : Bytes) (len : Nat) (h : 4 ≤ msg.length) :
    (withLength msg len).length = msg.length := by
  obtain ⟨a, b, c, d, rest, rfl⟩ := exists_cons4 msg h
  simp [withLength_cons4]

theorem withLength_withLength (msg : Bytes) (x y : Nat) (h : 4 ≤ msg.length) :
    withLength (withLength msg x) y = withLength msg y := by
  obtain ⟨a, b, c, d, rest, rfl⟩ := exists_cons4 msg h
  simp [withLength_cons4]

theorem take_withLength (msg : Bytes) (len n : Nat) (h : 4 ≤ n) (hm : 4 ≤ msg.length) :
    (withLength msg len).take n = withLength (msg.take n) len := by
  obtain ⟨a, b, c, d, rest, rfl⟩ := exists_cons4 msg hm
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp [withLength_cons4, List.take_succ_cons]

/-- The HMAC input a receiver reconstructs at the MESSAGE-INTEGRITY offset is exactly the
text the sender authenticated (for every HMAC function). -/
theorem integrityText_appendIntegrity (mac : Bytes → Bytes → Bytes) (key m : Bytes)
    (h : 20 ≤ m.length) :
    integrityText (appendIntegrity mac key m) m.length 20 = withLength m (m.length - 20 + 24) := by
  unfold integrityText appendIntegrity
  rw [List.take_left' (length_withLength _ _ (by omega)),
    withLength_withLength _ _ _ (by omega)]
  congr 1; omega

/-- With a 20-octet HMAC, the Length that `appendIntegrity` declares is the number of
octets after the header. -/
theorem appendIntegrity_length (mac : Bytes → Bytes → Bytes) (key m : Bytes)
    (hmac : ∀ t, (mac key t).length = 20) (h : 20 ≤ m.length) :
    (appendIntegrity mac key m).length = 20 + (m.length - 20 + 24) := by
  unfold appendIntegrity
  rw [List.length_append, length_withLength _ _ (by omega)]
  simp only [encodeAttr, enc16, List.length_append, List.length_cons, List.length_nil, hmac,
    List.length_replicate,
    show pad4 20 = 0 from rfl]
  omega

/-- Octets 2-3 of a message with its Length replaced are that Length. -/
theorem withLength_field (msg : Bytes) (len : Nat) (h : 4 ≤ msg.length) (rest : Bytes) :
    ((withLength msg len ++ rest).drop 2).take 2 = enc16 len := by
  obtain ⟨a, b, c, d, r, rfl⟩ := exists_cons4 msg h
  simp [withLength_cons4, enc16]

/-- With a 20-octet HMAC and a resulting body under 2^16 octets, the Length field
`appendIntegrity` writes decodes to the number of octets after the header. -/
theorem appendIntegrity_lengthField (mac : Bytes → Bytes → Bytes) (key m : Bytes)
    (hmac : ∀ t, (mac key t).length = 20) (h : 20 ≤ m.length)
    (hb : m.length - 20 + 24 < 65536) :
    be (((appendIntegrity mac key m).drop 2).take 2) = (appendIntegrity mac key m).length - 20 := by
  rw [appendIntegrity_length mac key m hmac h]
  unfold appendIntegrity
  rw [withLength_field _ _ (by omega), be_enc16]
  omega

/-- For a resulting body under 2^16 octets, the Length field `appendFingerprint` writes
decodes to the number of octets after the header. -/
theorem appendFingerprint_lengthField (m : Bytes) (h : 20 ≤ m.length)
    (hb : m.length - 20 + 8 < 65536) :
    be (((appendFingerprint m).drop 2).take 2) = (appendFingerprint m).length - 20 := by
  have hl := length_withLength m (m.length - 20 + 8) (by omega)
  unfold appendFingerprint
  rw [withLength_field _ _ (by omega), be_enc16]
  simp only [List.length_append, hl, encodeAttr, enc16, enc32, List.length_cons, List.length_nil,
    List.length_replicate, show pad4 4 = 0 from rfl]
  omega

/-- Appending FINGERPRINT after an integrity attribute leaves that attribute's HMAC
input unchanged: the Length adjustment of §14.5 exists for this. -/
theorem integrityText_appendFingerprint (msg : Bytes) (off vlen : Nat) (h4 : 4 ≤ off)
    (hoff : off ≤ msg.length) :
    integrityText (appendFingerprint msg) off vlen = integrityText msg off vlen := by
  unfold integrityText appendFingerprint
  rw [List.take_append_of_le_length (by rw [length_withLength _ _ (by omega)]; omega),
    take_withLength _ _ _ h4 (by omega), withLength_withLength _ _ _ (by simp; omega)]

/-- The FINGERPRINT that `appendFingerprint` writes is the §14.7 value of the octets
before it. -/
theorem fingerprint_appendFingerprint (m : Bytes) (h : 20 ≤ m.length) :
    (appendFingerprint m).take ((appendFingerprint m).length - 8) =
      withLength m (m.length - 20 + 8) ∧
    be ((appendFingerprint m).drop ((appendFingerprint m).length - 4)) =
      fingerprintOf (withLength m (m.length - 20 + 8)) := by
  have hl := length_withLength m (m.length - 20 + 8) (by omega)
  have hlt : fingerprintOf (withLength m (m.length - 20 + 8)) < 4294967296 :=
    UInt32.toNat_lt _
  have hA : appendFingerprint m = withLength m (m.length - 20 + 8) ++
      ([128, 40, 0, 4] ++ enc32 (fingerprintOf (withLength m (m.length - 20 + 8)))) := by
    simp only [appendFingerprint, encodeAttr, show enc16 0x8028 = [128, 40] from rfl,
      show (enc32 (fingerprintOf (withLength m (m.length - 20 + 8)))).length = 4 from rfl,
      show enc16 4 = [0, 4] from rfl, show pad4 4 = 0 from rfl, List.replicate_zero,
      List.append_nil, List.cons_append, List.nil_append]
  have hlen : (appendFingerprint m).length = m.length + 8 := by
    rw [hA]; simp [hl, enc32]
  rw [hlen]
  constructor
  · rw [hA, show m.length + 8 - 8 = (withLength m (m.length - 20 + 8)).length by omega,
      List.take_left' rfl]
  · rw [hA, ← List.append_assoc,
      show m.length + 8 - 4 = (withLength m (m.length - 20 + 8) ++ [128, 40, 0, 4]).length by
        simp [hl],
      List.drop_left' rfl, be_enc32, Nat.mod_eq_of_lt hlt]

theorem processedAttrs_nil : processedAttrs [] = [] := rfl

/-- `processedAttrs` attribute by attribute: after MESSAGE-INTEGRITY only
MESSAGE-INTEGRITY-SHA256 and FINGERPRINT are kept; after MESSAGE-INTEGRITY-SHA256 only
FINGERPRINT, when no MESSAGE-INTEGRITY follows; any other attribute is kept and the pass
continues. -/
theorem processedAttrs_cons (a : Attr) (as : List Attr) :
    processedAttrs (a :: as) =
      if a.type = 0x0008 then a :: as.filter (fun b => b.type = 0x001C || b.type = 0x8028)
      else if (decide (a.type = 0x001C) && as.all (fun b => decide (b.type ≠ 0x0008))) = true then
        a :: as.filter (fun b => b.type = 0x8028)
      else a :: processedAttrs as := by
  by_cases h : a.type = 0x0008
  · simp only [processedAttrs, processedAttrsAux, h, ↓reduceIte]
  · have hall : (as.all fun b => decide (b.type ≠ 0x0008)) =
        !(as.any fun b => decide (b.type = 0x0008)) := by
      induction as with
      | nil => rfl
      | cons b bs ih =>
        rw [List.all_cons, List.any_cons, ih]
        by_cases hb : b.type = 0x0008 <;> simp [hb]
    have hany : ((a :: as).any fun b => decide (b.type = 0x0008)) =
        as.any fun b => decide (b.type = 0x0008) := by
      simp [h]
    show processedAttrsAux _ (a :: as) = _
    rw [hany, hall]
    simp only [processedAttrsAux, h, ↓reduceIte]
    rfl

end Stun
