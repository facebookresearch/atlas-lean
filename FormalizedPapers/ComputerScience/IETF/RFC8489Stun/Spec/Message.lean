/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8489Stun.Bytes

/-!
# RFC 8489 §5 header and §14 attribute framing

The header (Figure 2), the §5 shape and the §6.3 cookie and length checks, and the TLV
attribute walk of §14 (Figure 4) with 32-bit padding. A message is one whole datagram:
Length covers exactly the octets after the header.
-/

namespace Stun

/-- The magic cookie (§5). -/
def magicCookie : Nat := 0x2112A442

/-- The magic cookie in network byte order. -/
def cookieBytes : Bytes := [0x21, 0x12, 0xA4, 0x42]

/-- The fixed fields of Figure 2. `msgType` includes the two leading bits. -/
structure Header where
  /-- The message type, with the two leading bits. -/
  msgType : Nat
  /-- The message length: the octets after the 20-octet header. -/
  length : Nat
  /-- The magic cookie field. -/
  cookie : Nat
  /-- The 96-bit transaction ID. -/
  tid : Bytes
deriving DecidableEq, Repr

/-- Split off the 20-octet header; `none` if fewer than 20 octets. -/
def readHeader : Bytes → Option (Header × Bytes)
  | t0 :: t1 :: l0 :: l1 :: c0 :: c1 :: c2 :: c3 :: rest =>
    if rest.length < 12 then none
    else some (⟨be [t0, t1], be [l0, l1], be [c0, c1, c2, c3], rest.take 12⟩, rest.drop 12)
  | _ => none

/-- The transaction ID `readHeader` returns is always 96 bits. -/
theorem readHeader_tid_length (d : Bytes) (h : Header) (rest : Bytes)
    (hr : readHeader d = some (h, rest)) : h.tid.length = 12 := by
  unfold readHeader at hr
  split at hr
  · rename_i r
    by_cases hc : r.length < 12
    · rw [ite_eq_left hc] at hr; exact nomatch hr
    · rw [ite_eq_right hc] at hr
      cases hr
      simp only [List.length_take]; omega
  · exact nomatch hr

/-- §5 and §6.3: the two most significant bits are zero, the Magic Cookie is 0x2112A442,
and the length is "sensible": a multiple of 4 (§5) equal to the `avail` octets after the
header. Equality reads §6.3 for one message per datagram (UDP); a stream transport would
need a prefix parser. -/
def Header.ok (h : Header) (avail : Nat) : Bool :=
  decide (h.msgType < 0x4000) && decide (h.cookie = magicCookie) && decide (h.length % 4 = 0) &&
    decide (h.length = avail)

/-- One attribute: Type and the Value octets (Length is `value.length`). -/
structure Attr where
  /-- The attribute type. -/
  type : Nat
  /-- The value octets, without padding. -/
  value : Bytes
deriving DecidableEq, Repr

/-- The §14 walk with fuel. Each step reads Type and Length, takes Length value octets
and skips the padding to the next 32-bit boundary without reading it ("MUST be ignored
by the receiver").

Complexity: a step checks that its value and padding are present with a bounded `take`,
never the length of the whole remaining body, so it touches only its own Type, Length,
value and padding octets and a walk is linear in the body. `walkAttrs_succ` restates the
step with `rest.length`. -/
def walkAttrs : Nat → Bytes → Option (List Attr)
  | _, [] => some []
  | n + 1, t0 :: t1 :: l0 :: l1 :: rest =>
    let len := be [l0, l1]
    let size := len + pad4 len
    if (rest.take size).length < size then none
    else (walkAttrs n (rest.drop size)).map (⟨be [t0, t1], rest.take len⟩ :: ·)
  | _, _ => none

/-- §14: the body is exactly a sequence of padded TLVs. Each step consumes at least 4
octets, so `body.length` is enough fuel. Linear in `body.length` (see `walkAttrs`);
`Examples/Limits.lean` runs it on a 65,532-octet body of 16,383 empty attributes. -/
def parseAttrs (body : Bytes) : Option (List Attr) := walkAttrs body.length body

/-- §5, §6.3, §14 for one received datagram: header checks, then the `length` octets
after the header are the attributes. -/
def parseMessage (dgram : Bytes) : Option (Header × List Attr) :=
  match readHeader dgram with
  | none => none
  | some (h, rest) =>
    if h.ok rest.length then (parseAttrs (rest.take h.length)).map (h, ·) else none

/-- Encoding of one attribute with zero padding (§14: "MUST be set to zero on
sending"). -/
def encodeAttr (a : Attr) : Bytes :=
  enc16 a.type ++ enc16 a.value.length ++ a.value ++ List.replicate (pad4 a.value.length) 0

/-- The encoding of a list of attributes, each padded (§14). -/
def encodeAttrs : List Attr → Bytes
  | [] => []
  | a :: as => encodeAttr a ++ encodeAttrs as

/-- Fits the 16-bit Type and Length fields. -/
def Attr.Encodable (a : Attr) : Prop := a.type < 65536 ∧ a.value.length < 65536

/-- On-wire size of an attribute. -/
def attrSize (a : Attr) : Nat := 4 + a.value.length + pad4 a.value.length

/-- Header octets for a message of `length` body octets. -/
def encodeHeader (msgType length : Nat) (tid : Bytes) : Bytes :=
  enc16 msgType ++ enc16 length ++ cookieBytes ++ tid

/-! ## Framing theorems -/

theorem pad4_lt (n : Nat) : pad4 n < 4 := by unfold pad4; omega

theorem pad4_add_mod (n : Nat) : (n + pad4 n) % 4 = 0 := by unfold pad4; omega

theorem length_encodeAttr (a : Attr) : (encodeAttr a).length = attrSize a := by
  simp [encodeAttr, enc16, attrSize]
  omega

theorem encodeAttrs_cons (a : Attr) (as : List Attr) :
    encodeAttrs (a :: as) =
      UInt8.ofNat (a.type / 256) :: UInt8.ofNat a.type ::
      UInt8.ofNat (a.value.length / 256) :: UInt8.ofNat a.value.length ::
      (a.value ++ List.replicate (pad4 a.value.length) 0 ++ encodeAttrs as) := by
  simp [encodeAttrs, encodeAttr, enc16]

/-- One step of the walk, stated with the length of the whole remaining body: the bounded
check in `walkAttrs` decides the same condition, so the walk keeps this meaning. -/
theorem walkAttrs_succ (n : Nat) (t0 t1 l0 l1 : UInt8) (rest : Bytes) :
    walkAttrs (n + 1) (t0 :: t1 :: l0 :: l1 :: rest) =
      if rest.length < be [l0, l1] + pad4 (be [l0, l1]) then none
      else (walkAttrs n (rest.drop (be [l0, l1] + pad4 (be [l0, l1])))).map
        (⟨be [t0, t1], rest.take (be [l0, l1])⟩ :: ·) := by
  have h : (rest.take (be [l0, l1] + pad4 (be [l0, l1]))).length <
      be [l0, l1] + pad4 (be [l0, l1]) ↔ rest.length < be [l0, l1] + pad4 (be [l0, l1]) := by
    rw [List.length_take]
    constructor <;> intro _ <;> omega
  simp only [walkAttrs, h]

/-- §14 padding is ignored on receive: a step reads the value and resumes after the padding,
so padding octets of any content (of the right count) give the same walk. -/
theorem walkAttrs_padding (n : Nat) (t0 t1 l0 l1 : UInt8) (v p p' rest : Bytes)
    (hv : v.length = be [l0, l1]) (hp : p.length = pad4 (be [l0, l1]))
    (hp' : p'.length = pad4 (be [l0, l1])) :
    walkAttrs (n + 1) (t0 :: t1 :: l0 :: l1 :: (v ++ p ++ rest)) =
      walkAttrs (n + 1) (t0 :: t1 :: l0 :: l1 :: (v ++ p' ++ rest)) := by
  have hl : (v ++ p ++ rest).length = (v ++ p' ++ rest).length := by simp [hp, hp']
  have ht : ∀ q : Bytes, (v ++ q ++ rest).take (be [l0, l1]) = v := fun q => by
    rw [List.append_assoc, List.take_left' hv]
  have hd : ∀ q : Bytes, q.length = pad4 (be [l0, l1]) →
      (v ++ q ++ rest).drop (be [l0, l1] + pad4 (be [l0, l1])) = rest := fun q hq =>
    List.drop_left' (by simp [hv, hq])
  rw [walkAttrs_succ, walkAttrs_succ, hl, ht, ht, hd p hp, hd p' hp']

theorem walkAttrs_encodeAttrs (as : List Attr) (h : ∀ a ∈ as, a.Encodable) :
    ∀ n, as.length ≤ n → walkAttrs n (encodeAttrs as) = some as := by
  induction as with
  | nil => intro n _; cases n <;> rfl
  | cons a as ih =>
    intro n hn
    obtain ⟨ht, hl⟩ := h a (List.mem_cons_self ..)
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases n with
    | zero => simp at hn
    | succ n =>
      have hbe : be [UInt8.ofNat (a.value.length / 256), UInt8.ofNat a.value.length] =
          a.value.length := by
        rw [← enc16, be_enc16]; omega
      have htype : be [UInt8.ofNat (a.type / 256), UInt8.ofNat a.type] = a.type := by
        rw [← enc16, be_enc16]; omega
      have htake : (a.value ++ List.replicate (pad4 a.value.length) 0 ++ encodeAttrs as).take
          a.value.length = a.value := by
        rw [List.append_assoc, List.take_left' rfl]
      have hdrop : (a.value ++ List.replicate (pad4 a.value.length) 0 ++ encodeAttrs as).drop
          (a.value.length + pad4 a.value.length) = encodeAttrs as :=
        List.drop_left' (by simp)
      have hlen : ¬(a.value ++ List.replicate (pad4 a.value.length) 0 ++ encodeAttrs as).length <
          a.value.length + pad4 a.value.length := by simp
      rw [encodeAttrs_cons, walkAttrs_succ]
      simp only [hbe, htype, hlen, ↓reduceIte]
      rw [hdrop, htake, ih' n (by simp at hn; omega)]
      rfl

/-- Encoding then parsing returns the attributes whose types and value lengths fit in 16 bits
(§14 round trip). -/
theorem parseAttrs_encodeAttrs (as : List Attr) (h : ∀ a ∈ as, a.Encodable) :
    parseAttrs (encodeAttrs as) = some as := by
  apply walkAttrs_encodeAttrs as h
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [encodeAttrs, List.length_append, length_encodeAttr, List.length_cons]
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    unfold attrSize; omega

/-- A successful walk consumes the body exactly: it is the encoding of the result up to
the padding octets, which the walk does not read. -/
theorem walkAttrs_length (n : Nat) (body : Bytes) (as : List Attr)
    (h : walkAttrs n body = some as) : body.length = (as.map attrSize).sum := by
  induction n generalizing body as with
  | zero =>
    cases body with
    | nil => simp [walkAttrs] at h; subst h; rfl
    | cons _ _ => simp [walkAttrs] at h
  | succ n ih =>
    match body, h with
    | [], h => simp [walkAttrs] at h; subst h; rfl
    | [_], h => simp [walkAttrs] at h
    | [_, _], h => simp [walkAttrs] at h
    | [_, _, _], h => simp [walkAttrs] at h
    | t0 :: t1 :: l0 :: l1 :: rest, h =>
      rw [walkAttrs_succ] at h
      split at h
      · simp at h
      · rename_i hlen
        obtain ⟨as', h', rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih _ _ h'
        have hl : (rest.take (be [l0, l1])).length = be [l0, l1] := by
          rw [List.length_take]; omega
        simp only [List.length_drop] at this
        simp only [List.map_cons, List.sum_cons, attrSize, hl, List.length_cons]
        omega

theorem sum_attrSize_mod (as : List Attr) : (as.map attrSize).sum % 4 = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, attrSize]
    have := pad4_add_mod a.value.length
    omega

/-- §5: a body the walk accepts has a length that is a multiple of 4. -/
theorem parseAttrs_length_mod (body : Bytes) (as : List Attr) (h : parseAttrs body = some as) :
    body.length % 4 = 0 := by
  rw [walkAttrs_length _ _ _ h]
  exact sum_attrSize_mod as

/-! ## Comprehension-required attributes (§14, §6.3) -/

/-- §14: types 0x0000-0x7FFF are comprehension-required. -/
def comprehensionRequired (t : Nat) : Bool := t < 0x8000

/-- The unknown comprehension-required attributes of a message, for an agent that
understands `known`. §6.3.1: a request with any gets a 420 response; §6.3.2: an
indication is discarded; §6.3.3: a success response is discarded and the transaction
fails; §6.3.4: an error response fails the transaction. -/
def unknownRequired (known : Nat → Bool) (as : List Attr) : List Nat :=
  (as.filter fun a => comprehensionRequired a.type && !known a.type).map (·.type)

end Stun
