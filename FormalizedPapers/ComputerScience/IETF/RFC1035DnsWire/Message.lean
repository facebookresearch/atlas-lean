/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Name

/-!
# Header, question and TCP framing (RFC 1035 §4.1.1, §4.1.2, §4.2.2)

A message starts with a 12-octet header of six 16-bit fields; the question section follows at
offset 12 (§4.1.1). A question is a name, then QTYPE and QCLASS (§4.1.2). Over TCP each message is
prefixed with its length as two octets (§4.2.2).
-/

namespace DnsWire

/-- The six header fields (RFC 1035 §4.1.1); `flags` holds QR, Opcode, AA, TC, RD, RA, Z and
RCODE. -/
structure Header where
  /-- ID: the query identifier copied into the reply. -/
  id : Nat
  /-- The second 16-bit word: QR, Opcode, AA, TC, RD, RA, Z and RCODE. -/
  flags : Nat
  /-- QDCOUNT: entries in the question section. -/
  qdcount : Nat
  /-- ANCOUNT: resource records in the answer section. -/
  ancount : Nat
  /-- NSCOUNT: name server resource records in the authority section. -/
  nscount : Nat
  /-- ARCOUNT: resource records in the additional section. -/
  arcount : Nat
deriving DecidableEq, Repr

/-- The header at the start of `m`, if `m` has 12 octets. -/
def parseHeader (m : Bytes) : Option Header :=
  match readU16 m 0, readU16 m 2, readU16 m 4, readU16 m 6, readU16 m 8, readU16 m 10 with
  | some a, some b, some c, some d, some e, some f => some ⟨a, b, c, d, e, f⟩
  | _, _, _, _, _, _ => none

/-- The header's 12 octets. -/
def encodeHeader (h : Header) : Bytes :=
  u16 h.id ++ u16 h.flags ++ u16 h.qdcount ++ u16 h.ancount ++ u16 h.nscount ++ u16 h.arcount

/-- A question (RFC 1035 §4.1.2). -/
structure Question where
  /-- QNAME: the domain name asked about. -/
  qname : Name
  /-- QTYPE: the type of the query. -/
  qtype : Nat
  /-- QCLASS: the class of the query. -/
  qclass : Nat
deriving DecidableEq, Repr

/-- The question at offset `off` and the offset after it. -/
def parseQuestion (m : Bytes) (off : Nat) : Option (Question × Nat) :=
  match decodeName m off with
  | none => none
  | some (n, e) =>
    match readU16 m e, readU16 m (e + 2) with
    | some t, some c => some (⟨n, t, c⟩, e + 4)
    | _, _ => none

/-- The first question: the header counts at least one, and it starts at offset 12. -/
def firstQuestion (m : Bytes) : Option Question :=
  match parseHeader m with
  | some h => if 0 < h.qdcount then (parseQuestion m 12).map Prod.fst else none
  | none => none

/-- A standard query (RD set) for one name, class IN. -/
def query (id : Nat) (n : Name) (qtype : Nat) : Bytes :=
  encodeHeader ⟨id, 256, 1, 0, 0, 0⟩ ++ encodeName n ++ u16 qtype ++ u16 1

/-- RFC 1035 §4.2.2: the message prefixed with its length as two octets. The length field holds
messages under 65536 octets; for longer input it holds the length mod 65536
(`tcpUnframe_tcpFrame` assumes the bound). -/
def tcpFrame (m : Bytes) : Bytes := u16 m.length ++ m

/-- The message a TCP stream starts with, if all of it is present. -/
def tcpUnframe (b : Bytes) : Option Bytes :=
  match readU16 b 0 with
  | some n => if 2 + n ≤ b.length then some ((b.drop 2).take n) else none
  | none => none

theorem length_encodeHeader (h : Header) : (encodeHeader h).length = 12 := by
  simp [encodeHeader, length_u16]

theorem readU16_drop (m : Bytes) (i j : Nat) : readU16 (m.drop i) j = readU16 m (i + j) := by
  simp [readU16, List.getElem?_drop, Nat.add_assoc]

theorem readU16_drop_zero (m : Bytes) (i : Nat) : readU16 (m.drop i) 0 = readU16 m i := by
  simp [readU16_drop]

theorem parseHeader_encodeHeader (h : Header) (rest : Bytes) (h1 : h.id < 65536)
    (h2 : h.flags < 65536) (h3 : h.qdcount < 65536) (h4 : h.ancount < 65536)
    (h5 : h.nscount < 65536) (h6 : h.arcount < 65536) :
    parseHeader (encodeHeader h ++ rest) = some h := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  simp only [parseHeader, encodeHeader, readU16, u16, be16, List.cons_append,
    List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, UInt8.toNat_ofNat',
    Option.some.injEq, Header.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A standard query parses back to its question. -/
theorem firstQuestion_query (id qtype : Nat) (n : Name) (hn : NameOk n) (hid : id < 65536)
    (ht : qtype < 65536) : firstQuestion (query id n qtype) = some ⟨n, qtype, 1⟩ := by
  unfold firstQuestion query
  rw [List.append_assoc, List.append_assoc, parseHeader_encodeHeader _ _ hid (by simp)
    (by simp) (by simp) (by simp) (by simp)]
  simp only [Nat.zero_lt_one, ite_true]
  have hd : (encodeHeader ⟨id, 256, 1, 0, 0, 0⟩ ++ (encodeName n ++ (u16 qtype ++ u16 1))).drop 12
      = encodeName n ++ (u16 qtype ++ u16 1) := by
    rw [List.drop_append_of_le_length (by simp [length_encodeHeader])]
    simp [length_encodeHeader]
  have hdrop : (encodeHeader ⟨id, 256, 1, 0, 0, 0⟩ ++ (encodeName n ++ (u16 qtype ++ u16 1))).drop
      (12 + wireLen n) = u16 qtype ++ u16 1 := by
    rw [show 12 + wireLen n = (encodeHeader ⟨id, 256, 1, 0, 0, 0⟩ ++ encodeName n).length by
      simp [length_encodeHeader, length_encodeName], ← List.append_assoc, List.drop_left]
  have r0 : readU16 (encodeHeader ⟨id, 256, 1, 0, 0, 0⟩ ++ (encodeName n ++ (u16 qtype ++ u16 1)))
      (12 + wireLen n) = some qtype := by
    rw [← readU16_drop_zero, hdrop, readU16_u16 _ ht]
  have r2 : readU16 (encodeHeader ⟨id, 256, 1, 0, 0, 0⟩ ++ (encodeName n ++ (u16 qtype ++ u16 1)))
      (12 + wireLen n + 2) = some 1 := by
    rw [← readU16_drop, hdrop]; simp [readU16, u16, be16]
  unfold parseQuestion
  rw [decodeName_encodeName _ 12 n _ hd hn]
  simp only [r0, r2, Option.map_some]

theorem tcpUnframe_tcpFrame (m rest : Bytes) (h : m.length < 65536) :
    tcpUnframe (tcpFrame m ++ rest) = some m := by
  simp only [tcpUnframe, tcpFrame, List.append_assoc, readU16_u16 _ h, length_u16,
    List.length_append]
  simp [u16]

/-- In a TCP stream the message's octet `i` sits at `i + 2`. -/
theorem tcpFrame_getElem (m : Bytes) (i : Nat) : (tcpFrame m)[i + 2]? = m[i]? := by
  simp [tcpFrame, u16]

end DnsWire
