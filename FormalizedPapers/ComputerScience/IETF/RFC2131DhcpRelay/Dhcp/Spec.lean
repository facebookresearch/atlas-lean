/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC2131DhcpRelay.Prelude

/-!
# DHCPv4 message format, option walk and relay-agent rules

Sources (README.md records each RFC text's URL and SHA-256; the texts are not committed):

* RFC 2131 §2 (Figure 1, Table 1, Figure 2), §3 (magic cookie), §4.1 (the last option is
  END; BROADCAST delivery);
* RFC 2132 §2 (option encoding), §3.1 (PAD), §3.2 (END), §9.6 (message type), §9.10
  (maximum DHCP message size);
* RFC 3046 §2.0 (Relay Agent Information option), §2.1 (agent operation), §2.1.1
  (reforwarded requests);
* RFC 1542 §2.1, §4.1, §4.1.1, §4.1.2 (relay-agent processing; RFC 2131 §2 points to
  RFC 1542 for the interaction with relay agents);
* RFC 1812 §4.2.2.11, §4.2.3.1, §5.3.7 (IPv4 address forms, read for RFC 1542 §4.1's Martian
  address filtering and for the relay address and `giaddr` checks).

The spec is executable. Decisions that RFC text leaves to configuration (trusted
circuits, the hop threshold, whether appending the agent option fits, the network prefixes the
agent knows) are parameters.
-/

namespace DhcpRelay.Dhcp.Spec

open DhcpRelay

/-! ## Message format (RFC 2131 §2, §3) -/

/-- Octets before the options field: Figure 1 fields `op` through `file`. -/
def fixedLen : Nat := 236

/-- RFC 2131 §3: the options field starts with 99, 130, 83, 99. -/
def magicCookie : Bytes := [99, 130, 83, 99]

/-- RFC 2131 Table 1: `op` values. -/
def bootRequest : UInt8 := 1
/-- BOOTREPLY. -/
def bootReply : UInt8 := 2

/-- PAD (RFC 2132 §3.1). -/
def optPad : UInt8 := 0
/-- END (RFC 2132 §3.2). -/
def optEnd : UInt8 := 255
/-- RFC 2132 §9.6. A relay needs only its presence, to tell DHCP from BOOTP; the spec does
not check its length (1) or value (1 to 8 after erratum 486). -/
def optMsgType : UInt8 := 53
/-- Maximum DHCP Message Size (RFC 2132 §9.10). -/
def optMaxMsgSize : UInt8 := 57
/-- Relay Agent Information (RFC 3046 §2.0). -/
def optAgent : UInt8 := 82

/-- RFC 3046 §2.0: Agent Circuit ID sub-option. -/
def subOptCircuitId : UInt8 := 1

/-- RFC 2132 §9.10: the minimum legal maximum message size. -/
def minMaxMsgSize : Nat := 576

/-- RFC 1542 §2.1: the minimal BOOTP message (UDP data) is 300 octets. -/
def bootpMinLen : Nat := 300

/-- UDP ports (RFC 2131 §4.1). -/
def portServer : Nat := 67
/-- The BOOTP client port (RFC 1542 §4.1). -/
def portClient : Nat := 68

/-- The fixed part of Figure 1. Multi-octet fields keep their wire octets. -/
structure Header where
  /-- `op`: BOOTREQUEST or BOOTREPLY. -/
  op : UInt8
  /-- `htype`: hardware address type. -/
  htype : UInt8
  /-- `hlen`: hardware address length. -/
  hlen : UInt8
  /-- `hops`: incremented by each relay agent. -/
  hops : UInt8
  /-- `xid`: transaction ID (4 octets). -/
  xid : Bytes
  /-- `secs` (2 octets). -/
  secs : Bytes
  /-- `flags` (2 octets); the leftmost bit is BROADCAST. -/
  flags : Bytes
  /-- `ciaddr`: client IP address. -/
  ciaddr : Bytes
  /-- `yiaddr`: "your" (client) IP address. -/
  yiaddr : Bytes
  /-- `siaddr`: next server IP address. -/
  siaddr : Bytes
  /-- `giaddr`: relay agent IP address. -/
  giaddr : Bytes
  /-- `chaddr`: client hardware address (16 octets). -/
  chaddr : Bytes
  /-- `sname`: server host name (64 octets). -/
  sname : Bytes
  /-- `file`: boot file name (128 octets). -/
  file : Bytes
deriving DecidableEq, Repr

/-- Decode Figure 1. Defined exactly when the fixed part is present. -/
def decodeHeader (bs : Bytes) : Option Header :=
  if bs.length < fixedLen then none
  else some
    { op := bs.getD 0 0, htype := bs.getD 1 0, hlen := bs.getD 2 0, hops := bs.getD 3 0,
      xid := slice bs 4 4, secs := slice bs 8 2, flags := slice bs 10 2,
      ciaddr := slice bs 12 4, yiaddr := slice bs 16 4, siaddr := slice bs 20 4,
      giaddr := slice bs 24 4, chaddr := slice bs 28 16, sname := slice bs 44 64,
      file := slice bs 108 128 }

/-- RFC 2131 §2, Table 1: the widths of the fixed part's multi-octet fields (`xid` 4 octets, `secs`
and `flags` 2, `ciaddr`, `yiaddr`, `siaddr` and `giaddr` 4, `chaddr` 16, `sname` 64, `file` 128).
Every header `decodeHeader` produces has them (`decodeHeader_wf`), and the relay functions accept
only such headers. -/
def Header.wf (h : Header) : Bool :=
  decide (h.xid.length = 4) && decide (h.secs.length = 2) && decide (h.flags.length = 2) &&
    decide (h.ciaddr.length = 4) && decide (h.yiaddr.length = 4) && decide (h.siaddr.length = 4) &&
    decide (h.giaddr.length = 4) && decide (h.chaddr.length = 16) && decide (h.sname.length = 64) &&
    decide (h.file.length = 128)

/-- A decoded header has the widths of RFC 2131 Table 1. -/
theorem decodeHeader_wf {bs : Bytes} {h : Header} (hd : decodeHeader bs = some h) : h.wf = true := by
  unfold decodeHeader at hd
  split at hd
  · cases hd
  · rename_i hlen
    cases hd
    simp only [fixedLen] at hlen
    simp only [Header.wf, slice_length, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The `options` field: everything after the fixed part. -/
def optionsField (bs : Bytes) : Bytes := bs.drop fixedLen

/-- RFC 2131 §3: a DHCP message's options field starts with the magic cookie. -/
def hasMagicCookie (bs : Bytes) : Bool := decide ((optionsField bs).take 4 = magicCookie)

/-- RFC 2131 Figure 2: BROADCAST is the leftmost bit of the two-octet `flags` field, i.e.
the high bit of its first octet. -/
def broadcastBit (flags : Bytes) : Bool := decide (128 ≤ (flags.getD 0 0).toNat)

/-! ## Option walk (RFC 2132 §2, §3.1, §3.2) -/

/-- One option: PAD (code 0, one octet), END (code 255, one octet), or a tagged item with
a length octet followed by that many data octets. -/
inductive Item where
  | pad
  | stop
  | tlv (code : UInt8) (data : Bytes)
deriving DecidableEq, Repr

/-- The options seen up to and including END (`endSeen`), or up to a tagged item whose
length octet is missing or declares more octets than remain (`malformed`). -/
inductive Walk where
  | ok (items : List Item) (endSeen : Bool)
  | malformed (items : List Item)
deriving DecidableEq, Repr

/-- Prefix an item to a walk result. -/
def Walk.cons (i : Item) : Walk → Walk
  | .ok is e => .ok (i :: is) e
  | .malformed is => .malformed (i :: is)

/-- The items of a walk result. -/
def Walk.items : Walk → List Item
  | .ok is _ => is
  | .malformed is => is

/-- The walk with explicit fuel; `walk` supplies enough (each step consumes an octet). -/
def walkAux : Nat → Bytes → Walk
  | 0, _ => .malformed []
  | _ + 1, [] => .ok [] false
  | n + 1, [b] =>
    if b = optPad then (walkAux n []).cons .pad
    else if b = optEnd then .ok [.stop] true
    else .malformed []
  | n + 1, b :: l :: body =>
    if b = optPad then (walkAux n (l :: body)).cons .pad
    else if b = optEnd then .ok [.stop] true
    else match splitExact l.toNat [] body with
      | some (d, rest) => (walkAux n rest).cons (.tlv b d)
      | none => .malformed []

/-- RFC 2132 §2 option walk; octets after END are not options (§3.2). Each tagged item's data
are split off in one pass (`splitExact`), so the walk is linear in the options field. -/
def walk (bs : Bytes) : Walk := walkAux (bs.length + 1) bs

/-- One step of `walkAux` on a tagged item, with the split written out. -/
theorem walkAux_cons_cons (n : Nat) (b l : UInt8) (body : Bytes) :
    walkAux (n + 1) (b :: l :: body) =
      if b = optPad then (walkAux n (l :: body)).cons .pad
      else if b = optEnd then .ok [.stop] true
      else if l.toNat ≤ body.length then
        (walkAux n (body.drop l.toNat)).cons (.tlv b (body.take l.toNat))
      else .malformed [] := by
  simp only [walkAux, splitExact_eq, List.reverse_nil, List.nil_append]
  by_cases h : l.toNat ≤ body.length <;> simp [h]

theorem walkAux_fuel (n m : Nat) (bs : Bytes) (hn : bs.length < n) (hm : bs.length < m) :
    walkAux n bs = walkAux m bs := by
  induction n generalizing bs m with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    cases m with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ m =>
      match bs, hn, hm with
      | [], _, _ => simp [walkAux]
      | [b], hn, hm =>
        simp only [walkAux]
        rw [ih m [] (by simp at hn; omega) (by simp at hm; omega)]
      | b :: l :: body, hn, hm =>
        simp only [List.length_cons] at hn hm
        rw [walkAux_cons_cons, walkAux_cons_cons]
        rw [ih m (l :: body) (by simp; omega) (by simp; omega),
          ih m (body.drop l.toNat) (by simp [List.length_drop]; omega)
            (by simp [List.length_drop]; omega)]

theorem walk_nil : walk [] = .ok [] false := rfl

theorem walk_pad (rest : Bytes) : walk (optPad :: rest) = (walk rest).cons .pad := by
  cases rest with
  | nil => rfl
  | cons l body => simp [walk, walkAux_cons_cons]

theorem walk_end (rest : Bytes) : walk (optEnd :: rest) = .ok [.stop] true := by
  cases rest with
  | nil => rfl
  | cons l body => simp [walk, walkAux_cons_cons, optPad, optEnd]

theorem walk_short (b : UInt8) (h0 : b ≠ optPad) (h1 : b ≠ optEnd) :
    walk [b] = .malformed [] := by
  simp [walk, walkAux, h0, h1]

theorem walk_tlv (b l : UInt8) (body : Bytes) (h0 : b ≠ optPad) (h1 : b ≠ optEnd)
    (hl : l.toNat ≤ body.length) :
    walk (b :: l :: body) =
      (walk (body.drop l.toNat)).cons (.tlv b (body.take l.toNat)) := by
  simp only [walk, List.length_cons, walkAux_cons_cons, h0, h1, hl, ite_true, ite_false]
  rw [walkAux_fuel _ ((body.drop l.toNat).length + 1) _ (by simp [List.length_drop]; omega)
    (by omega)]

theorem walk_overrun (b l : UInt8) (body : Bytes) (h0 : b ≠ optPad) (h1 : b ≠ optEnd)
    (hl : body.length < l.toNat) : walk (b :: l :: body) = .malformed [] := by
  have : ¬ l.toNat ≤ body.length := by omega
  simp only [walk, List.length_cons, walkAux_cons_cons, h0, h1, this, ite_false]

/-! ## Encoding and the round trip -/

/-- Wire form of one item. -/
def Item.encode : Item → Bytes
  | .pad => [optPad]
  | .stop => [optEnd]
  | .tlv c d => c :: UInt8.ofNat d.length :: d

/-- A tagged item uses a code other than PAD and END and carries at most 255 octets. -/
def Item.WF : Item → Prop
  | .tlv c d => c ≠ optPad ∧ c ≠ optEnd ∧ d.length < 256
  | .pad => True
  | .stop => False

/-- Concatenated wire form. -/
def encodeItems (is : List Item) : Bytes := is.flatMap Item.encode

theorem encodeItems_cons (i : Item) (is : List Item) :
    encodeItems (i :: is) = i.encode ++ encodeItems is := by
  simp [encodeItems]

/-- Encoding well-formed items followed by END walks back to the same items. Octets after
END are ignored, which is what makes trailing PAD fill harmless. -/
theorem walk_encodeItems (is : List Item) (rest : Bytes) (h : ∀ i ∈ is, i.WF) :
    walk (encodeItems is ++ optEnd :: rest) = .ok (is ++ [.stop]) true := by
  induction is with
  | nil => exact walk_end rest
  | cons i is ih =>
    have hi := h i (List.mem_cons_self ..)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [encodeItems_cons]
    cases i with
    | pad =>
      simp only [Item.encode, List.cons_append, List.nil_append]
      rw [walk_pad, ht]
      rfl
    | stop => exact absurd hi id
    | tlv c d =>
      obtain ⟨h0, h1, hd⟩ := hi
      have hlen : (UInt8.ofNat d.length).toNat = d.length := by
        simp [UInt8.toNat_ofNat']
        omega
      simp only [Item.encode, List.cons_append, List.append_assoc]
      rw [walk_tlv c _ _ h0 h1 (by rw [hlen]; simp)]
      rw [hlen, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length,
        List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_length, ht]
      rfl

/-- Encoding well-formed options without END walks back to the same options, END not seen. -/
theorem walk_encodeItems_noEnd (is : List Item) (h : ∀ i ∈ is, i.WF) :
    walk (encodeItems is) = .ok is false := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi := h i (List.mem_cons_self ..)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [encodeItems_cons]
    cases i with
    | pad =>
      simp only [Item.encode, List.cons_append, List.nil_append]
      rw [walk_pad, ht]
      rfl
    | stop => exact absurd hi id
    | tlv c d =>
      obtain ⟨h0, h1, hd⟩ := hi
      have hlen : (UInt8.ofNat d.length).toNat = d.length := by
        simp [UInt8.toNat_ofNat']
        omega
      simp only [Item.encode, List.cons_append]
      rw [walk_tlv c _ _ h0 h1 (by rw [hlen]; simp)]
      rw [hlen, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length,
        List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_length, ht]
      rfl

theorem Walk.items_cons (i : Item) (w : Walk) : (w.cons i).items = i :: w.items := by
  cases w <;> rfl

/-- Every item `walkAux` reads is END or well-formed (`Item.WF`). -/
theorem walkAux_wf (n : Nat) (bs : Bytes) : ∀ i ∈ (walkAux n bs).items, i = .stop ∨ i.WF := by
  induction n generalizing bs with
  | zero => simp [walkAux, Walk.items]
  | succ n ih =>
    match bs with
    | [] => simp [walkAux, Walk.items]
    | [b] =>
      simp only [walkAux]
      split
      · intro i hi
        rw [Walk.items_cons, List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact .inr trivial
        · exact ih [] i hi
      · split
        · intro i hi
          simp only [Walk.items, List.mem_singleton] at hi
          exact .inl hi
        · intro i hi
          simp [Walk.items] at hi
    | b :: l :: body =>
      rw [walkAux_cons_cons]
      split
      · intro i hi
        rw [Walk.items_cons, List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact .inr trivial
        · exact ih _ i hi
      · rename_i h0
        split
        · intro i hi
          simp only [Walk.items, List.mem_singleton] at hi
          exact .inl hi
        · rename_i h1
          split
          · intro i hi
            rw [Walk.items_cons, List.mem_cons] at hi
            rcases hi with rfl | hi
            · refine .inr ⟨h0, h1, ?_⟩
              have := l.toNat_lt
              simp only [List.length_take]
              omega
            · exact ih _ i hi
          · intro i hi
            simp [Walk.items] at hi

/-- Every item `walk` reads is END or well-formed. -/
theorem walk_wf (bs : Bytes) : ∀ i ∈ (walk bs).items, i = .stop ∨ i.WF := walkAux_wf _ _

/-- The octets `walkAux` reads are the encoding of the items it returns, followed, when it stops at
END, by the octets after END, and by nothing otherwise. -/
theorem walkAux_prefix (n : Nat) (bs : Bytes) {is : List Item} {e : Bool}
    (h : walkAux n bs = .ok is e) : ∃ rest, bs = encodeItems is ++ rest ∧ (e = false → rest = []) := by
  induction n generalizing bs is e with
  | zero => simp [walkAux] at h
  | succ n ih =>
    match bs with
    | [] =>
      simp only [walkAux, Walk.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun _ => rfl⟩
    | [b] =>
      simp only [walkAux] at h
      split at h
      · rename_i hb
        cases hw : walkAux n [] with
        | ok is' e' =>
          rw [hw] at h
          simp only [Walk.cons, Walk.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rest, hr, he⟩ := ih [] hw
          refine ⟨rest, ?_, he⟩
          rw [encodeItems_cons, List.append_assoc, ← hr, hb]
          rfl
        | malformed _ =>
          rw [hw] at h
          simp [Walk.cons] at h
      · split at h
        · rename_i hb
          simp only [Walk.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], by simp [encodeItems, Item.encode, hb], fun h => absurd h (by decide)⟩
        · simp at h
    | b :: l :: body =>
      rw [walkAux_cons_cons] at h
      split at h
      · rename_i hb
        cases hw : walkAux n (l :: body) with
        | ok is' e' =>
          rw [hw] at h
          simp only [Walk.cons, Walk.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rest, hr, he⟩ := ih (l :: body) hw
          refine ⟨rest, ?_, he⟩
          rw [encodeItems_cons, List.append_assoc, ← hr, hb]
          rfl
        | malformed _ =>
          rw [hw] at h
          simp [Walk.cons] at h
      · rename_i h0
        split at h
        · rename_i hb
          simp only [Walk.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨l :: body, by simp [encodeItems, Item.encode, hb], fun h => absurd h (by decide)⟩
        · rename_i h1
          split at h
          · rename_i hl
            cases hw : walkAux n (body.drop l.toNat) with
            | ok is' e' =>
              rw [hw] at h
              simp only [Walk.cons, Walk.ok.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨rest, hr, he⟩ := ih (body.drop l.toNat) hw
              refine ⟨rest, ?_, he⟩
              have hlen : UInt8.ofNat (body.take l.toNat).length = l := by
                rw [List.length_take, Nat.min_eq_left hl]
                exact UInt8.ofNat_toNat
              rw [encodeItems_cons, List.append_assoc, ← hr]
              simp only [Item.encode, hlen, List.cons_append, List.take_append_drop]
            | malformed _ =>
              rw [hw] at h
              simp [Walk.cons] at h
          · simp at h

/-- The octets `walk` reads are the encoding of the items it returns, followed, when it stops at
END, by the octets after END, and by nothing otherwise. -/
theorem walk_prefix {bs : Bytes} {is : List Item} {e : Bool} (h : walk bs = .ok is e) :
    ∃ rest, bs = encodeItems is ++ rest ∧ (e = false → rest = []) := walkAux_prefix _ _ h

/-! ## Option values -/

/-- The code of a tagged item. -/
def Item.code? : Item → Option UInt8
  | .tlv c _ => some c
  | _ => none

/-- Some item carries code `c`. -/
def hasCode (c : UInt8) (is : List Item) : Bool := is.any (fun i => decide (i.code? = some c))

/-- The data of the first item with code `c`. -/
def firstData (c : UInt8) : List Item → Option Bytes
  | [] => none
  | .tlv c' d :: is => if c' = c then some d else firstData c is
  | _ :: is => firstData c is

/-- RFC 2132 §9.10: the value is an unsigned 16-bit integer in a two-octet option. -/
def decodeMaxMsgSize (d : Bytes) : Option Nat :=
  match d with
  | [hi, lo] => some (be16 hi lo)
  | _ => none

/-- The maximum DHCP message size a client declares (RFC 2132 §9.10). -/
def maxMsgSize (is : List Item) : Option Nat :=
  (firstData optMaxMsgSize is).bind decodeMaxMsgSize

/-- Option Overload (RFC 2132 §9.3). -/
def optOverload : UInt8 := 52

/-- RFC 2132 §9.3 and RFC 2131 §4.1: the header fields that also hold options, in the order they are
read: `file` for value 1, `sname` for 2, `file` then `sname` for 3 ("The 'file' field MUST be
interpreted next (if the 'option overload' option indicates that the 'file' field contains DHCP
options), followed by the 'sname' field"); none without an Option Overload option. `none` when the
option is not one octet of value 1, 2 or 3 ("its length is 1. Legal values for this option are"
1, 2 and 3). -/
def overloadedFields (h : Header) (opts : List Item) : Option (List Bytes) :=
  match firstData optOverload opts with
  | none => some []
  | some [v] =>
    if v = 1 then some [h.file] else if v = 2 then some [h.sname]
    else if v = 3 then some [h.file, h.sname] else none
  | some _ => none

/-- The options the given fields hold, each read by `walk` from its first octet (RFC 2131 §4.1: the
options in these fields "MUST begin with the first octet of the field"); `none` if a field does not
walk. -/
def walkFields : List Bytes → Option (List Item)
  | [] => some []
  | f :: fs =>
    match walk f with
    | .ok is _ => (walkFields fs).map (is ++ ·)
    | .malformed _ => none

/-- The options a message carries in overloaded `file` and `sname` fields; `none` when the Option
Overload value is invalid or an overloaded field does not walk. -/
def overloadItems (h : Header) (opts : List Item) : Option (List Item) :=
  (overloadedFields h opts).bind walkFields

theorem hasCode_append (c : UInt8) (is js : List Item) :
    hasCode c (is ++ js) = (hasCode c is || hasCode c js) := by
  simp [hasCode, List.any_append]

/-- RFC 3046 §2.0: a Relay Agent Information option holding one Agent Circuit ID. The option's
one-octet length covers the whole sub-option (code, length, ID), so the ID has at most 253
octets; `none` for a longer one. -/
def circuitIdOption (circuitId : Bytes) : Option Item :=
  if circuitId.length ≤ 253 then
    some (.tlv optAgent (subOptCircuitId :: UInt8.ofNat circuitId.length :: circuitId))
  else none

/-- The Agent Information field splits exactly into SubOpt/Length/Value tuples and does not end
with a sub-option of code 255 (RFC 3046 §2.0: "a sequence of SubOpt/Length/Value tuples for each
sub-option"; "No 'pad' sub-option is defined, and the Information field shall NOT be terminated with
a 255 sub-option"), with explicit fuel; `agentOk` supplies enough (each tuple takes at least two
octets). -/
def subOptsAux : Nat → Bytes → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | _ + 1, [_] => false
  | n + 1, c :: l :: rest =>
    match splitExact l.toNat [] rest with
    | some (_, []) => decide (c ≠ 255)
    | some (_, r :: rs) => subOptsAux n (r :: rs)
    | none => false

/-- RFC 3046 §2.0: a valid Relay Agent Information option: code 82, and an Agent Information field
that splits exactly into SubOpt/Length/Value tuples, the last not of code 255, with at least one
sub-option ("the minimum
Relay Agent Information length is two (2)") and at most 255 octets, which the option's one-octet
length (RFC 2132 §2) can hold. -/
def agentOk : Item → Bool
  | .tlv c d =>
    decide (c = optAgent) && decide (2 ≤ d.length) && decide (d.length ≤ 255) &&
      subOptsAux (d.length + 1) d
  | _ => false

/-- Every option `circuitIdOption` builds is a valid agent option. -/
theorem circuitIdOption_agentOk {circuitId : Bytes} {a : Item}
    (h : circuitIdOption circuitId = some a) : agentOk a = true := by
  unfold circuitIdOption at h
  split at h
  · rename_i hl
    cases h
    have hk : (UInt8.ofNat circuitId.length).toNat = circuitId.length := by
      simp [UInt8.toNat_ofNat']
      omega
    have hsplit : splitExact (UInt8.ofNat circuitId.length).toNat [] circuitId =
        some (circuitId, []) := by
      rw [splitExact_eq, hk]
      simp
    have hs : subOptsAux (circuitId.length + 1 + 1 + 1)
        (subOptCircuitId :: UInt8.ofNat circuitId.length :: circuitId) = true := by
      simp only [subOptsAux]
      rw [hsplit]
      simp [subOptCircuitId]
    simp only [agentOk, List.length_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trivial, by omega⟩, by omega⟩, hs⟩
  · cases h

/-- A valid agent option is a well-formed item (`Item.WF`). -/
theorem agentOk_wf {a : Item} (h : agentOk a = true) : a.WF := by
  cases a with
  | tlv c d =>
    simp only [agentOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, -⟩, hd⟩, -⟩ := h
    subst hc
    exact ⟨by decide, by decide, by omega⟩
  | pad => simp [agentOk] at h
  | stop => simp [agentOk] at h

/-- RFC 3046 §2.1: `agent` is a Relay Agent Information option (code 82), the last option, before
END when END is present ("SHALL add it as the last option (but before 'End Option' 255, if
present)"), and the only option 82: an agent adds one only when none is present (on a trusted
circuit "the relay agent does NOT add a 'second' relay agent option"). The option itself is valid
(`agentOk`). -/
def AgentLast (w : Walk) (agent : Item) : Prop :=
  agentOk agent = true ∧
    ∃ pre, Item.stop ∉ pre ∧ hasCode optAgent pre = false ∧
      (w = .ok (pre ++ [agent, .stop]) true ∨ w = .ok (pre ++ [agent]) false)

/-- A walk result whose items hold END only as the last item, there exactly when END was seen.
Every result of `walk` has this shape (`walk_endLast`). -/
def Walk.EndLast : Walk → Prop
  | .ok is true => ∃ pre, Item.stop ∉ pre ∧ is = pre ++ [.stop]
  | .ok is false => Item.stop ∉ is
  | .malformed _ => True

theorem Walk.endLast_cons (i : Item) (hi : i ≠ .stop) (w : Walk) (h : w.EndLast) :
    (w.cons i).EndLast := by
  match w, h with
  | .ok is true, h =>
    obtain ⟨pre, hp, rfl⟩ := h
    exact ⟨i :: pre, by simp [hp, Ne.symm hi], rfl⟩
  | .ok is false, h =>
    simp only [Walk.EndLast] at h
    simp [Walk.cons, Walk.EndLast, h, Ne.symm hi]
  | .malformed _, _ => trivial

theorem walkAux_endLast (n : Nat) (bs : Bytes) : (walkAux n bs).EndLast := by
  induction n generalizing bs with
  | zero => simp [walkAux, Walk.EndLast]
  | succ n ih =>
    match bs with
    | [] => simp [walkAux, Walk.EndLast]
    | [b] =>
      simp only [walkAux]
      split
      · exact Walk.endLast_cons _ (fun h => Item.noConfusion h) _ (ih [])
      · split
        · exact ⟨[], by simp, rfl⟩
        · trivial
    | b :: l :: body =>
      rw [walkAux_cons_cons]
      split
      · exact Walk.endLast_cons _ (fun h => Item.noConfusion h) _ (ih _)
      · split
        · exact ⟨[], by simp, rfl⟩
        · split
          · exact Walk.endLast_cons _ (fun h => Item.noConfusion h) _ (ih _)
          · trivial

/-- The options seen by `walk` hold END only as the last item, there exactly when END was seen. -/
theorem walk_endLast (bs : Bytes) : (walk bs).EndLast := walkAux_endLast _ _

/-- RFC 3046 §2.1: add the agent option `agent` to a request's options "as the last option (but before
'End Option' 255, if present)": before the first END, or after the last option when there is none. -/
def addAgentOption (agent : Item) : List Item → List Item
  | [] => [agent]
  | i :: rest => if i = .stop then agent :: i :: rest else i :: addAgentOption agent rest

theorem addAgentOption_noEnd (agent : Item) :
    ∀ is : List Item, Item.stop ∉ is → addAgentOption agent is = is ++ [agent]
  | [], _ => rfl
  | i :: rest, h => by
    simp only [List.mem_cons, not_or] at h
    simp [addAgentOption, Ne.symm h.1, addAgentOption_noEnd agent rest h.2]

theorem addAgentOption_end (agent : Item) :
    ∀ pre : List Item, Item.stop ∉ pre →
      addAgentOption agent (pre ++ [.stop]) = pre ++ [agent, .stop]
  | [], _ => by simp [addAgentOption]
  | i :: rest, h => by
    simp only [List.mem_cons, not_or] at h
    simp [addAgentOption, Ne.symm h.1, addAgentOption_end agent rest h.2]

/-- Adding a valid agent option to the options of a walk result that carry no option 82 places it
where `AgentLast` requires. -/
theorem addAgentOption_agentLast {agent : Item} (ha : agentOk agent = true) {is : List Item}
    {e : Bool} (h : (Walk.ok is e).EndLast) (hn : hasCode optAgent is = false) :
    AgentLast (.ok (addAgentOption agent is) e) agent := by
  cases e with
  | true =>
    obtain ⟨pre, hp, rfl⟩ := h
    refine ⟨ha, pre, hp, ?_, .inl (by rw [addAgentOption_end agent pre hp])⟩
    simp only [hasCode, List.any_append, Bool.or_eq_false_iff] at hn ⊢
    exact hn.1
  | false =>
    exact ⟨ha, is, h, hn, .inr (by rw [addAgentOption_noEnd agent is h])⟩

/-! ## IPv4 addresses (RFC 1812 §4.2.2.11, §4.2.3.1, §5.3.7) -/

/-- The value of an octet string in network byte order: the 32-bit value of a four-octet IPv4
address. -/
def ip4Val (a : Bytes) : Nat := a.foldl (fun v o => v * 256 + o.toNat) 0

/-- An IPv4 address with a network-prefix length, as in `10.0.0.1/24`. In RFC 1812 §4.2.2.11's
notation `{ <Network-prefix>, <Host-number> }`, the network prefix is the first `len` bits of
`addr` and the host number the other `32 - len` bits. -/
structure Cidr4 where
  /-- The address (four octets). -/
  addr : Bytes
  /-- The network-prefix length in bits; a length above 32 counts as 32. -/
  len : Nat
deriving DecidableEq, Repr

/-- The prefix length of `c` in bits, a length above 32 counting as 32. -/
def Cidr4.plen (c : Cidr4) : Nat := min c.len 32

/-- `a` is a four-octet address in the network prefix of `c` (whose address has four octets): the
first `c.plen` bits of `a` and of `c.addr` agree. -/
def Cidr4.covers (c : Cidr4) (a : Bytes) : Bool :=
  decide (a.length = 4) && decide (c.addr.length = 4) &&
    decide (ip4Val a / 2 ^ (32 - c.plen) = ip4Val c.addr / 2 ^ (32 - c.plen))

/-- The host number of `a` in the network prefix of `c`: the last `32 - c.plen` bits of `a`. -/
def Cidr4.host (c : Cidr4) (a : Bytes) : Nat := ip4Val a % 2 ^ (32 - c.plen)

/-- `a` is in the network prefix of `c` with host number 0 (the network address) or -1 (all ones:
the directed broadcast), neither of which is a unicast address. RFC 1812 §4.2.2.11: "IP addresses
are not permitted to have the value 0 or -1 for the <Host-number> or <Network-prefix> fields except
in the special cases listed above. This implies that each of these fields will be at least two bits
long." The directed broadcast `{ <Network-prefix>, -1 }` is case (d) there, and §4.2.3.1 has a
router treat a packet addressed to `{ <Network-prefix>, 0 }` that it does not discard as an IP
broadcast. A prefix longer than 30 bits leaves fewer than two host-number bits, so every address in
it has host number 0 or -1. -/
def Cidr4.netOrBroadcast (c : Cidr4) (a : Bytes) : Bool :=
  c.covers a && (decide (c.host a = 0) || decide (c.host a = 2 ^ (32 - c.plen) - 1))

/-- The network-prefix field of `c`: the first `c.plen` bits of `c.addr`. -/
def Cidr4.prefixVal (c : Cidr4) : Nat := ip4Val c.addr / 2 ^ (32 - c.plen)

/-- RFC 1812 §4.2.2.11 for the network prefix of an address: "IP addresses are not permitted to have
the value 0 or -1 for the <Host-number> or <Network-prefix> fields except in the special cases
listed above. This implies that each of these fields will be at least two bits long." The address
has four octets, and its prefix field (`c.plen` bits) has at least two bits and is neither 0 nor -1
(all ones); the host-number field is checked per address by `Cidr4.netOrBroadcast`. -/
def Cidr4.prefixOk (c : Cidr4) : Bool :=
  decide (c.addr.length = 4) && decide (2 ≤ c.plen) && decide (c.prefixVal ≠ 0) &&
    decide (c.prefixVal ≠ 2 ^ c.plen - 1)

/-- The part of RFC 1812 §4.2.2.11 and §5.3.7 unicast validity that the address alone decides:
four octets, not on network 0 or 127, not multicast (224/4) and not reserved (240/4, which contains
`255.255.255.255`). A network address or directed broadcast depends on the network prefix, which
`validUnicast` checks. -/
def unicast4 (a : Bytes) : Bool :=
  match a with
  | [o, _, _, _] => decide (o ≠ 0) && decide (o ≠ 127) && decide (o.toNat < 224)
  | _ => false

/-! ## Relay agent: BOOTREQUEST (RFC 1542 §4.1, §4.1.1; RFC 3046 §2.1, §2.1.1) -/

/-- RFC 1542 §4.1: the relay agent processes datagrams to BOOTPS and silently discards
datagrams to BOOTPC. `requestVerdict` and `replyVerdict` decide what happens to a datagram to
BOOTPS. -/
def relayAcceptsPort (udpDst : Nat) : Bool := udpDst == portServer

/-- Relay configuration. RFC 1542 §4.1.1 lets the manager lower the hop threshold below 16
(default 4) but not raise it, so `requestVerdict` caps it at 16; RFC 3046 leaves circuit
trust to local administration. Addresses carry their network-prefix lengths, so the agent knows
the network address and the directed broadcast of each of its own networks. -/
structure RelayCfg where
  /-- The address the agent writes into a zero `giaddr`: an address of the interface the
  request arrived on (RFC 1542 §4.1.1). -/
  relayAddr : Bytes
  /-- The addresses of the interface the request arrived on, with their prefix lengths. -/
  ifaceAddrs : List Cidr4
  /-- The addresses of all the agent's interfaces, with their prefix lengths. The agent's own
  addresses (`RelayCfg.isOwn`) are these and `ifaceAddrs`. -/
  localAddrs : List Cidr4
  /-- Other network prefixes the agent knows, for instance routes; only the first `len` bits of
  each `addr` matter. Their network addresses and directed broadcasts are not unicast
  (`validUnicast`). -/
  otherNets : List Cidr4
  /-- The configured hop threshold (capped at 16 by `requestVerdict`). -/
  hopsThreshold : Nat
  /-- Whether the receiving circuit is trusted (RFC 3046 §2.1). -/
  trusted : Bool
deriving Repr

/-- The agent's own addresses with their network prefixes: `ifaceAddrs` and `localAddrs`. -/
def RelayCfg.ownNets (cfg : RelayCfg) : List Cidr4 := cfg.ifaceAddrs ++ cfg.localAddrs

/-- The network prefixes the agent knows: those of its own addresses and `otherNets`. -/
def RelayCfg.knownNets (cfg : RelayCfg) : List Cidr4 := cfg.ownNets ++ cfg.otherNets

/-- `a` is one of the agent's own addresses, on any interface. -/
def RelayCfg.isOwn (cfg : RelayCfg) (a : Bytes) : Bool :=
  cfg.ownNets.any fun c => decide (c.addr = a)

/-- A unicast address, judged with the network prefixes the agent knows: `unicast4`; not the
network address or the directed broadcast of a known prefix (`Cidr4.netOrBroadcast`); and not on one
of the agent's own networks whose prefix RFC 1812 §4.2.2.11 rules out (`Cidr4.prefixOk`: fewer than
two bits, 0 or -1). An entry of `otherNets` may be an aggregate route, whose prefix is not the
network prefix of the addresses in it, so it adds only exclusions of the first kind; an entry can
only remove addresses, never admit one. This is the one validity check for sources, relay addresses
and `giaddr` values. An address in a prefix the agent does not know is judged by `unicast4` alone;
RFC 1812 §4.2.3.1: "the router obviously cannot recognize addresses of the form { <Network-prefix>,
0 } if the router has no interface to that network prefix". -/
def validUnicast (cfg : RelayCfg) (a : Bytes) : Bool :=
  unicast4 a && !cfg.knownNets.any (fun c => c.netOrBroadcast a) &&
    !cfg.ownNets.any (fun c => c.covers a && !c.prefixOk)

/-- RFC 1542 §4.1: a relay agent accepts a BOOTREQUEST from source `0.0.0.0` and from legal
source addresses; other datagrams with illegal sources are discarded ("Martian address
filtering"; RFC 1812 §5.3.7: "An IP source address is invalid if it is a special IP address, as
defined in 4.2.2.11 or 5.3.7, or is not a unicast address"). `op` is the BOOTP `op` field. -/
def sourceOk (cfg : RelayCfg) (op : UInt8) (src : Bytes) : Bool :=
  validUnicast cfg src || (decide (op = bootRequest) && decide (src = zero4))

/-- A usable relay address (RFC 1542 §4.1.1): an address of the interface the request arrived on
that is a unicast address (`validUnicast`: not zero, loopback, multicast, reserved, the limited
broadcast, or a network address or directed broadcast of a known prefix, including its own; "The
relay agent MUST NOT, under any circumstances, fill the 'giaddr' field with a broadcast
address"). -/
def relayAddrOk (cfg : RelayCfg) : Bool :=
  validUnicast cfg cfg.relayAddr && cfg.ifaceAddrs.any fun c => decide (c.addr = cfg.relayAddr)

/-- What the relay does with a BOOTREQUEST. -/
inductive ReqVerdict where
  /-- Discard the request. -/
  | discard
  /-- Relay it with this `giaddr` and `hops`, adding the agent option or not. -/
  | forward (giaddr : Bytes) (hops : Nat) (addAgentOption : Bool)
  /-- Do not relay it, and leave it unmodified: it passes every check but uses IPsec AH or ESP.
  RFC 3046 §2.1: "Relay agents MUST NOT modify DHCP packets that use the IPSEC Authentication
  Header or IPSEC Encapsulating Security Payload", while relaying modifies a request (RFC 1542
  §4.1.1: "The value of the 'hops' field MUST be incremented", and a zero `giaddr` is filled). RFC
  3046 does not say such a packet is discarded; what else the node does with it is outside these
  rules. -/
  | notRelayed
deriving DecidableEq, Repr

/-- RFC 1542 §4.1, §4.1.1 and RFC 3046 §2.1, §2.1.1, for an agent configured to add the Relay
Agent Information option. `src`: the IP source address, checked by `sourceOk`. `opts`: the options
the request carries, as walks that end `.ok` read them (`relayRequest` passes those of the options
field and of any overloaded `file` and `sname` fields; RFC 3046 §2.1 adds the option to "any
recognized BOOTP or DHCP packet"); the request already carries option 82 when
`hasCode optAgent opts`. `fits`: appending the option stays
within the configured maximum or the MTU. `ipsec`: the packet uses IPsec AH or ESP; it is never forwarded, only
discarded or `notRelayed`. A `giaddr` that is not four octets, or a configuration that
`relayAddrOk` rejects, gives a discard. `requestVerdict_forward` states what every forwarded
request satisfies. -/
def requestVerdict (cfg : RelayCfg) (src : Bytes) (hops : Nat) (giaddr : Bytes)
    (ipsec : Bool) (opts : List Item) (fits : Bool) : ReqVerdict :=
  if !sourceOk cfg bootRequest src then .discard
  else if giaddr.length ≠ 4 then .discard
  else if min cfg.hopsThreshold 16 < hops then .discard
  else if giaddr = zero4 then
    if hasCode optAgent opts && !cfg.trusted then .discard
    else if !relayAddrOk cfg then .discard
    else if ipsec then .notRelayed
    else .forward cfg.relayAddr (hops + 1) (!hasCode optAgent opts && fits)
  else if cfg.isOwn giaddr then .discard
  else if !validUnicast cfg giaddr then .discard
  else if ipsec then .notRelayed
  else .forward giaddr (hops + 1) false

/-- A forwarded request uses no IPsec, has a legal source and at most the hop threshold, gets
`hops` incremented, and carries a unicast `giaddr` (`validUnicast`). A zero `giaddr` is replaced by
the relay address (`relayAddrOk`), and the agent option is added unless one is present (allowed only
on a trusted circuit) or it does not fit; a nonzero `giaddr` is kept, is not the agent's own, and no
option is added (RFC 3046 §2.1.1). -/
theorem requestVerdict_forward {cfg : RelayCfg} {src : Bytes} {hops : Nat} {g : Bytes}
    {ipsec : Bool} {opts : List Item} {fits : Bool} {g' : Bytes} {n : Nat} {add : Bool}
    (hv : requestVerdict cfg src hops g ipsec opts fits = .forward g' n add) :
    ipsec = false ∧ sourceOk cfg bootRequest src = true ∧ hops ≤ min cfg.hopsThreshold 16 ∧
      n = hops + 1 ∧ validUnicast cfg g' = true ∧
      ((g = zero4 ∧ g' = cfg.relayAddr ∧ relayAddrOk cfg = true ∧
          (hasCode optAgent opts = true → cfg.trusted = true) ∧
          add = (!hasCode optAgent opts && fits)) ∨
        (g ≠ zero4 ∧ g' = g ∧ cfg.isOwn g = false ∧ add = false)) := by
  unfold requestVerdict at hv
  by_cases hs : sourceOk cfg bootRequest src = true <;> simp only [hs] at hv <;> simp at hv
  by_cases hl : g.length = 4 <;> simp only [hl] at hv <;> simp at hv
  by_cases hh : min cfg.hopsThreshold 16 < hops <;> simp only [hh] at hv <;> simp at hv
  by_cases hz : g = zero4
  · simp only [hz, ite_true] at hv
    cases ap : hasCode optAgent opts <;> cases tr : cfg.trusted <;> cases ra : relayAddrOk cfg <;>
      cases ip : ipsec <;> simp [ap, tr, ra, ip] at hv
    all_goals
      obtain ⟨rfl, rfl, rfl⟩ := hv
      simp_all [relayAddrOk]
  · simp only [hz, ite_false] at hv
    cases ow : cfg.isOwn g <;> cases vu : validUnicast cfg g <;> cases ip : ipsec <;>
      simp [ow, vu, ip] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    simp_all

/-- The options a forwarded request carries: the received options `is`, with the agent option `agent`
added (`addAgentOption`) when the verdict says so (RFC 3046 §2.1), and otherwise unchanged (RFC 3046
§2.1.1: "WITHOUT adding any relay agent options"; RFC 1542 §4.1.1: "All other BOOTP fields MUST be
preserved intact"); `none` for a verdict that does not forward. -/
def forwardOptions (agent : Item) (is : List Item) : ReqVerdict → Option (List Item)
  | .forward _ _ true => some (addAgentOption agent is)
  | .forward _ _ false => some is
  | _ => none

/-- A request that `requestVerdict` forwards with the agent option carries the valid agent option
`agent` as its last option, before END when the request had one, and as its only option 82
(`AgentLast`), for the options `walk` read from the request. -/
theorem forwardOptions_agentLast {agent : Item} (ha : agentOk agent = true) {bs : Bytes}
    {is : List Item} {e : Bool} (hw : walk bs = .ok is e) {cfg : RelayCfg} {src : Bytes}
    {hops : Nat} {g : Bytes} {ipsec fits : Bool} {g' : Bytes} {n : Nat}
    (hv : requestVerdict cfg src hops g ipsec is fits = .forward g' n true) :
    ∃ os, forwardOptions agent is (requestVerdict cfg src hops g ipsec is fits) = some os ∧
      AgentLast (.ok os e) agent := by
  have hn : hasCode optAgent is = false := by
    rcases (requestVerdict_forward hv).2.2.2.2.2 with ⟨-, -, -, -, hadd⟩ | ⟨-, -, -, hadd⟩
    · revert hadd
      cases hasCode optAgent is <;> simp
    · cases hadd
  rw [hv]
  exact ⟨_, rfl, addAgentOption_agentLast ha (hw ▸ walk_endLast bs) hn⟩

/-- A request that already carries option 82 is never forwarded with a second one: RFC 3046 §2.1
discards it on an untrusted circuit, and on a trusted one "the relay agent does NOT add a 'second'
relay agent option"; a forwarded request keeps its options. -/
theorem forwardOptions_present {agent : Item} {cfg : RelayCfg} {src : Bytes} {hops : Nat}
    {g : Bytes} {ipsec : Bool} {is : List Item} {fits : Bool} {os : List Item}
    (hp : hasCode optAgent is = true)
    (hf : forwardOptions agent is (requestVerdict cfg src hops g ipsec is fits) = some os) :
    os = is := by
  generalize hv : requestVerdict cfg src hops g ipsec is fits = v at hf
  match v, hv, hf with
  | .forward g' n add, hv, hf =>
    have hadd : add = false := by
      rcases (requestVerdict_forward hv).2.2.2.2.2 with ⟨-, -, -, -, h⟩ | ⟨-, -, -, h⟩
      · simp [h, hp]
      · exact h
    subst hadd
    simp only [forwardOptions, Option.some.injEq] at hf
    exact hf.symm
  | .discard, _, hf => simp [forwardOptions] at hf
  | .notRelayed, _, hf => simp [forwardOptions] at hf

/-- The options octets `bs`, whose walk read `opts`, with the agent option `agent` inserted before
END, or appended when there is no END: the encoding of `opts` with the agent option added
(`addAgentOption`), followed by the octets after END, which are kept (RFC 3046 §2.1). -/
def insertAgent (agent : Item) (opts : List Item) (bs : Bytes) : Bytes :=
  encodeItems (addAgentOption agent opts) ++ bs.drop (encodeItems opts).length

/-- `insertAgent` inserts the encoding of the agent option into the received octets, right before
END or at the end, and changes nothing else; the walk of the result reads the received options with
the agent option added. -/
theorem insertAgent_spec {bs : Bytes} {opts : List Item} {e : Bool} {agent : Item}
    (hw : walk bs = .ok opts e) (ha : agentOk agent = true) :
    walk (insertAgent agent opts bs) = .ok (addAgentOption agent opts) e ∧
      ∃ front back, bs = front ++ back ∧ insertAgent agent opts bs = front ++ agent.encode ++ back ∧
        (back = [] ∨ back.head? = some optEnd) := by
  obtain ⟨rest, hr, he⟩ := walk_prefix hw
  have hdrop : bs.drop (encodeItems opts).length = rest := by
    rw [hr]
    simp
  have hwf : ∀ i ∈ opts, i = .stop ∨ i.WF := by
    have := walk_wf bs
    rw [hw] at this
    exact this
  have hend := walk_endLast bs
  rw [hw] at hend
  cases e with
  | true =>
    obtain ⟨pre, hp, rfl⟩ := hend
    have hpre : ∀ i ∈ pre ++ [agent], i.WF := by
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · rcases hwf i (List.mem_append_left _ hi) with rfl | h
        · exact absurd hi hp
        · exact h
      · rw [List.mem_singleton] at hi
        subst hi
        exact agentOk_wf ha
    have hins : insertAgent agent (pre ++ [.stop]) bs =
        encodeItems (pre ++ [agent]) ++ optEnd :: rest := by
      unfold insertAgent
      rw [hdrop, addAgentOption_end agent pre hp]
      simp [encodeItems, Item.encode]
    refine ⟨?_, encodeItems pre, optEnd :: rest, ?_, ?_, .inr rfl⟩
    · rw [hins, addAgentOption_end agent pre hp]
      have h2 : pre ++ [agent, Item.stop] = (pre ++ [agent]) ++ [.stop] := by simp
      rw [h2]
      exact walk_encodeItems (pre ++ [agent]) rest hpre
    · rw [hr]
      simp [encodeItems, Item.encode]
    · rw [hins]
      simp [encodeItems]
  | false =>
    have hrest : rest = [] := he rfl
    subst hrest
    have hend' : Item.stop ∉ opts := hend
    have hall : ∀ i ∈ opts ++ [agent], i.WF := by
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · rcases hwf i hi with rfl | h
        · exact absurd hi hend'
        · exact h
      · rw [List.mem_singleton] at hi
        subst hi
        exact agentOk_wf ha
    have hins : insertAgent agent opts bs = encodeItems (opts ++ [agent]) := by
      unfold insertAgent
      rw [hdrop, addAgentOption_noEnd agent opts hend']
      simp
    refine ⟨?_, encodeItems opts, [], ?_, ?_, .inl rfl⟩
    · rw [hins, addAgentOption_noEnd agent opts hend']
      exact walk_encodeItems_noEnd _ hall
    · rw [hr]
    · rw [hins]
      simp [encodeItems]

/-- The packet a relay sends for a received BOOTREQUEST: UDP destination port `udpDst`, header `h`
(whose `hops` and `giaddr` the verdict reads) and `optBytes`, the octets of the options field after
the magic cookie. It is relayed only when sent to BOOTPS (`relayAcceptsPort`, RFC 1542 §4.1), when
`op` is BOOTREQUEST (RFC 1542 §2.1: "The 'op' (opcode) field of the message must contain either the
code for a BOOTREQUEST (1) or the code for a BOOTREPLY (2)"), when the header has the widths of RFC
2131 Table 1 (`Header.wf`), when its options octets walk (RFC 2132 §2) and so do any fields that an
Option Overload option designates (`overloadItems`; RFC 2132 §9.3), and when `requestVerdict` forwards
it. The verdict sees every option the request carries, in the options field and in overloaded fields,
so an option 82 anywhere in it counts as present (RFC 3046 §2.1); a request whose options cannot all
be read is not relayed, since the agent cannot tell whether option 82 is present. An agent option to
add must be valid (`agentOk`), else nothing is relayed. The relayed header has the verdict's
`giaddr` and `hops` and every other field unchanged (RFC 1542 §4.1.1: "All other BOOTP fields MUST
be preserved intact"). The relayed options octets are the received ones, with the agent option
inserted before END (or at the end) when the verdict adds it (`insertAgent`). -/
def relayRequest (cfg : RelayCfg) (src : Bytes) (udpDst : Nat) (ipsec : Bool) (optBytes : Bytes)
    (fits : Bool) (agent : Item) (h : Header) : Option (Header × Bytes) :=
  if !relayAcceptsPort udpDst || !decide (h.op = bootRequest) || !h.wf then none
  else match walk optBytes with
    | .malformed _ => none
    | .ok opts _ =>
      match overloadItems h opts with
      | none => none
      | some extra =>
        match requestVerdict cfg src h.hops.toNat h.giaddr ipsec (opts ++ extra) fits with
        | .forward g n add =>
          if add && !agentOk agent then none
          else some ({ h with giaddr := g, hops := UInt8.ofNat n },
            if add then insertAgent agent opts optBytes else optBytes)
        | _ => none

theorem unicast4_length {a : Bytes} (h : unicast4 a = true) : a.length = 4 := by
  unfold unicast4 at h
  split at h
  · rfl
  · cases h

theorem validUnicast_length {cfg : RelayCfg} {a : Bytes} (h : validUnicast cfg a = true) :
    a.length = 4 := by
  unfold validUnicast at h
  simp only [Bool.and_eq_true] at h
  exact unicast4_length h.1.1

/-- A relayed request was sent to BOOTPS with `op` BOOTREQUEST and a header of RFC 2131 Table 1's
widths, and so is the relayed header, which differs from the received one only in `giaddr` and
`hops`, incremented (RFC 1542 §4.1.1). Its options and those of any overloaded fields walk; when an
option 82 is among them, the options octets are relayed unchanged (no second option 82). Otherwise
the options octets are the received ones, unchanged, or with the valid agent option inserted before
END (or at the end) and nothing else changed; read back by `walk`, the agent option is then the last
option, before END when END is present, and the only option 82 (`AgentLast`, RFC 3046 §2.1). -/
theorem relayRequest_header {cfg : RelayCfg} {src : Bytes} {udpDst : Nat} {ipsec : Bool}
    {optBytes : Bytes} {fits : Bool} {agent : Item} {h h' : Header} {os : Bytes}
    (hr : relayRequest cfg src udpDst ipsec optBytes fits agent h = some (h', os)) :
    udpDst = portServer ∧ h.op = bootRequest ∧ h.wf = true ∧ h'.wf = true ∧
      { h' with giaddr := h.giaddr, hops := h.hops } = h ∧ h'.hops.toNat = h.hops.toNat + 1 ∧
      ∃ opts e extra, walk optBytes = .ok opts e ∧ overloadItems h opts = some extra ∧
        (hasCode optAgent (opts ++ extra) = true → os = optBytes) ∧
        (os = optBytes ∨ (agentOk agent = true ∧ walk os = .ok (addAgentOption agent opts) e ∧
          AgentLast (walk os) agent ∧
          ∃ front back, optBytes = front ++ back ∧ os = front ++ agent.encode ++ back)) := by
  unfold relayRequest at hr
  split at hr
  · simp at hr
  · rename_i hcond
    have hp : relayAcceptsPort udpDst = true := by
      revert hcond
      cases relayAcceptsPort udpDst <;> simp
    have ho : h.op = bootRequest := by
      revert hcond
      by_cases h1 : h.op = bootRequest <;> simp [h1]
    have hwfh : h.wf = true := by
      revert hcond
      cases h.wf <;> simp
    have hport : udpDst = portServer := by simpa [relayAcceptsPort] using hp
    cases hw : walk optBytes with
    | malformed _ => simp [hw] at hr
    | ok opts e =>
      simp only [hw] at hr
      cases hx : overloadItems h opts with
      | none => simp [hx] at hr
      | some extra =>
        simp only [hx] at hr
        generalize hv : requestVerdict cfg src h.hops.toNat h.giaddr ipsec (opts ++ extra) fits = v
          at hr
        match v, hv, hr with
        | .forward g n add, hv, hr =>
          obtain ⟨-, -, hh, hn, hg, -⟩ := requestVerdict_forward hv
          have hhops : (UInt8.ofNat n).toNat = h.hops.toNat + 1 := by
            simp only [UInt8.toNat_ofNat']
            omega
          have hglen := validUnicast_length hg
          have hwf' : ({ h with giaddr := g, hops := UInt8.ofNat n } : Header).wf = true := by
            simp only [Header.wf, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hwfh ⊢
            obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10⟩ := hwfh
            exact ⟨h1, h2, h3, h4, h5, h6, hglen, h8, h9, h10⟩
          cases add with
          | false =>
            simp at hr
            obtain ⟨rfl, rfl⟩ := hr
            exact ⟨hport, ho, hwfh, hwf', by cases h; rfl, hhops, opts, e, extra, rfl, hx,
              fun _ => rfl, .inl rfl⟩
          | true =>
            have hnone : hasCode optAgent (opts ++ extra) = false := by
              rcases (requestVerdict_forward hv).2.2.2.2.2 with
                ⟨-, -, -, -, hadd⟩ | ⟨-, -, -, hadd⟩
              · revert hadd
                cases hasCode optAgent (opts ++ extra) <;> simp
              · cases hadd
            have hnone' : hasCode optAgent opts = false := by
              rw [hasCode_append, Bool.or_eq_false_iff] at hnone
              exact hnone.1
            cases ha : agentOk agent with
            | false => simp [ha] at hr
            | true =>
              simp [ha] at hr
              obtain ⟨rfl, rfl⟩ := hr
              obtain ⟨hwire, front, back, hfb, hins, -⟩ := insertAgent_spec hw ha
              have hend := walk_endLast optBytes
              rw [hw] at hend
              refine ⟨hport, ho, hwfh, hwf', by cases h; rfl, hhops, opts, e, extra, rfl, hx, ?_,
                .inr ⟨rfl, hwire, ?_, front, back, hfb, hins⟩⟩
              · intro hc
                rw [hnone] at hc
                cases hc
              · rw [hwire]
                exact addAgentOption_agentLast ha hend hnone'
        | .discard, _, hr => simp at hr
        | .notRelayed, _, hr => simp at hr

/-! ## Relay agent: BOOTREPLY (RFC 1542 §4.1.2; RFC 2131 §4.1; RFC 3046 §2.1) -/

/-- Where a relayed reply goes, and the `giaddr` it carries. -/
structure ReplyOut where
  /-- Destination IP address. -/
  ipDst : Bytes
  /-- Destination link-layer address. -/
  macDst : Bytes
  /-- Destination UDP port. -/
  udpDst : Nat
  /-- The `giaddr` the relayed reply carries. -/
  giaddr : Bytes
deriving DecidableEq, Repr

/-- RFC 3046 §2.1: "The Relay Agent Information option echoed by a server MUST be removed by
either the relay agent or the trusted downstream network element which added it" when the reply
is forwarded to the client. This is the relay agent removing it: the options of the relayed reply
are the server's with every option 82 removed. -/
def replyOptions (is : List Item) : List Item :=
  is.filter fun i => !decide (i.code? = some optAgent)

/-- The relayed reply carries no Relay Agent Information option. -/
theorem replyOptions_no_agent (is : List Item) :
    ∀ i ∈ replyOptions is, i.code? ≠ some optAgent := by
  intro i hi
  simp only [replyOptions, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hi
  exact hi.2

/-- Every other option of the server's reply is relayed, in order. -/
theorem replyOptions_keep (i : Item) (is : List Item) (h : i.code? ≠ some optAgent) :
    replyOptions (i :: is) = i :: replyOptions is := by
  simp [replyOptions, h]

/-- What the relay does with a BOOTREPLY. -/
inductive ReplyVerdict where
  /-- Discard the reply. -/
  | discard
  /-- Do not relay it, and leave it unmodified: it passes every check but uses IPsec AH or ESP,
  which the agent must not modify (RFC 3046 §2.1), while relaying modifies a reply: the server
  sends it to the relay agent's "'DHCP server' port" (RFC 2131 §4.1) and the relayed reply "MUST
  have its UDP destination port set to BOOTPC (68)" (RFC 1542 §4.1.2), and its option 82 is
  removed (RFC 3046 §2.1). -/
  | notRelayed
  /-- Relay it to `out`, carrying these options. -/
  | relay (out : ReplyOut) (options : List Item)
deriving DecidableEq, Repr

/-- The client's link-layer address, for unicast delivery: RFC 2131 §4.1 sends the message "to the
IP address specified in the 'yiaddr' field and the link-layer address specified in the 'chaddr'
field", and in RFC 1542 §4.1.2 "The 'htype', 'hlen', and 'chaddr' fields supply the link-layer
hardware type, hardware address length, and hardware address of the client". It is the first `hlen`
octets of `chaddr`, a 16-octet field (RFC 2131 §2, Table 1); `none` when `hlen` is 0 or more than 16
(or more than `chaddr` holds), so that no client hardware address is known. -/
def clientHwAddr (h : Header) : Option Bytes :=
  if 0 < h.hlen.toNat ∧ h.hlen.toNat ≤ 16 ∧ h.hlen.toNat ≤ h.chaddr.length then
    some (h.chaddr.take h.hlen.toNat)
  else none

/-- Where a relayed reply goes (RFC 1542 §4.1.2, RFC 2131 §4.1): with BROADCAST set, to the limited
broadcast address and the client network's link-layer broadcast address `llBroadcast` (SHOULD);
otherwise to `yiaddr` and the client's hardware address (SHOULD), which needs `yiaddr` to be a
unicast address (`validUnicast`) and the hardware address to be known (`clientHwAddr`). Always to
UDP port BOOTPC (MUST), keeping `giaddr`. `none`: the reply cannot be delivered this way. This is
the delivery of a relay that can unicast to the client; the broadcast that RFC 1542 §4.1.2 and RFC
2131 §4.1 allow when unicasting is not possible is not modeled. -/
def replyDest (cfg : RelayCfg) (llBroadcast : Bytes) (h : Header) : Option ReplyOut :=
  if broadcastBit h.flags then some ⟨bcast4, llBroadcast, portClient, h.giaddr⟩
  else if validUnicast cfg h.yiaddr then
    (clientHwAddr h).map fun mac => ⟨h.yiaddr, mac, portClient, h.giaddr⟩
  else none

/-- RFC 1542 §4.1.2 with RFC 2131 §4.1 and RFC 3046 §2.1. Discard a reply from an illegal source
(`sourceOk`; `0.0.0.0` is allowed only for a BOOTREQUEST), one whose `op` is not BOOTREPLY (RFC
1542 §2.1), and one whose `giaddr` is not a unicast address (`validUnicast`) of the agent's own ("If
the content of the 'giaddr' field does not match one of the relay agent's directly-connected logical
interfaces, the BOOTREPLY messsage MUST be silently discarded"). Deliver it as `replyDest` says, with
every option 82 removed (`replyOptions`; the header is unchanged, `relayReply`); a reply that
`replyDest` cannot deliver (no BROADCAST, and `yiaddr` not unicast or no client hardware address) is
discarded. The link-layer broadcast address
of the client's network depends on its hardware type, so it is a parameter (`llBroadcast`;
`bcastMac` for Ethernet). `ipsec`: the reply uses IPsec AH or ESP; it is never relayed, only
discarded or `notRelayed`. `replyVerdict_relay` states what every relayed reply satisfies. -/
def replyVerdict (cfg : RelayCfg) (llBroadcast src : Bytes) (ipsec : Bool) (h : Header)
    (is : List Item) : ReplyVerdict :=
  if !sourceOk cfg bootReply src then .discard
  else if h.op ≠ bootReply then .discard
  else if !(validUnicast cfg h.giaddr && cfg.isOwn h.giaddr) then .discard
  else if h.yiaddr.length ≠ 4 then .discard
  else match replyDest cfg llBroadcast h with
    | none => .discard
    | some out => if ipsec then .notRelayed else .relay out (replyOptions is)

/-- A relayed reply uses no IPsec, has a legal source, `op` BOOTREPLY and a `giaddr` that is a unicast
address of the agent's own, which it keeps; it goes to BOOTPC, either broadcast or to a unicast `yiaddr` and the
client's hardware address, and carries the server's options without option 82. -/
theorem replyVerdict_relay {cfg : RelayCfg} {llBroadcast src : Bytes} {ipsec : Bool} {h : Header}
    {is : List Item} {out : ReplyOut} {opts : List Item}
    (hv : replyVerdict cfg llBroadcast src ipsec h is = .relay out opts) :
    ipsec = false ∧ sourceOk cfg bootReply src = true ∧ h.op = bootReply ∧
      validUnicast cfg h.giaddr = true ∧
      cfg.isOwn h.giaddr = true ∧ out.udpDst = portClient ∧ out.giaddr = h.giaddr ∧
      ((out.ipDst = bcast4 ∧ out.macDst = llBroadcast) ∨
        (out.ipDst = h.yiaddr ∧ validUnicast cfg h.yiaddr = true ∧
          clientHwAddr h = some out.macDst)) ∧
      opts = replyOptions is ∧ ∀ i ∈ opts, i.code? ≠ some optAgent := by
  unfold replyVerdict at hv
  by_cases hs : sourceOk cfg bootReply src = true <;> simp only [hs] at hv <;> simp at hv
  by_cases ho : h.op = bootReply <;> simp only [ho] at hv <;> simp at hv
  cases vg : validUnicast cfg h.giaddr <;> cases og : cfg.isOwn h.giaddr <;>
    simp [vg, og] at hv
  by_cases hy : h.yiaddr.length = 4 <;> simp only [hy] at hv <;> simp at hv
  cases hd : replyDest cfg llBroadcast h with
  | none => simp [hd] at hv
  | some o =>
    cases ip : ipsec <;> simp [hd, ip] at hv
    obtain ⟨rfl, rfl⟩ := hv
    unfold replyDest at hd
    cases bb : broadcastBit h.flags
    · cases vy : validUnicast cfg h.yiaddr <;> cases hw : clientHwAddr h <;>
        simp [bb, vy, hw] at hd
      subst hd
      exact ⟨rfl, hs, ho, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩, rfl, replyOptions_no_agent is⟩
    · simp only [bb, ite_true, Option.some.injEq] at hd
      subst hd
      exact ⟨rfl, hs, ho, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, rfl, replyOptions_no_agent is⟩

/-- The options of a relayed reply as they go on the wire: each Relay Agent Information option of the
server's options replaced by PAD options of the same total size. RFC 3046 §2.1 removes the option;
PAD (RFC 2132 §3.1) carries nothing, so the message keeps its size and every other octet its place,
and a reply that met RFC 1542 §2.1's 300-octet minimum still does. -/
def padAgent (is : List Item) : List Item :=
  is.flatMap fun i => if i.code? = some optAgent then List.replicate i.encode.length .pad else [i]

theorem padAgent_cons (i : Item) (is : List Item) :
    padAgent (i :: is) =
      (if i.code? = some optAgent then List.replicate i.encode.length .pad else [i]) ++
        padAgent is := by
  simp [padAgent]

theorem padAgent_append (is js : List Item) : padAgent (is ++ js) = padAgent is ++ padAgent js := by
  simp [padAgent, List.flatMap_append]

/-- No Relay Agent Information option remains. -/
theorem padAgent_no_agent (is : List Item) : ∀ i ∈ padAgent is, i.code? ≠ some optAgent := by
  intro i hi
  simp only [padAgent, List.mem_flatMap] at hi
  obtain ⟨j, -, hj⟩ := hi
  split at hj
  · rw [List.eq_of_mem_replicate hj]
    simp [Item.code?]
  · rw [List.mem_singleton] at hj
    subst hj
    assumption

/-- Options without option 82 are their own `padAgent`. -/
theorem padAgent_eq_self {is : List Item} (h : hasCode optAgent is = false) : padAgent is = is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [hasCode, List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    rw [padAgent_cons, ih h.2]
    simp [h.1]

/-- Apart from PAD, the wire options are the server's options without option 82, in order. -/
theorem padAgent_filter (is : List Item) :
    (padAgent is).filter (fun i => !decide (i = .pad)) =
      (replyOptions is).filter (fun i => !decide (i = .pad)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [padAgent_cons]
    by_cases hi : i.code? = some optAgent
    · have hro : replyOptions (i :: is) = replyOptions is := by simp [replyOptions, hi]
      have hrep : ∀ k, (List.replicate k Item.pad).filter (fun j => !decide (j = .pad)) = [] := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ, List.filter_cons_of_neg (by decide), ih]
      simp only [hi, ↓reduceIte]
      rw [List.filter_append, hrep, List.nil_append, ih, hro]
    · simp only [hi, ↓reduceIte]
      rw [replyOptions_keep i is hi, List.filter_append, ih, ← List.filter_append]
      rfl

/-- The wire options encode to as many octets as the server's options, when every option 82 is
well-formed. -/
theorem encodeItems_padAgent_length {is : List Item} (h : ∀ i ∈ is, i = .stop ∨ i.WF) :
    (encodeItems (padAgent is)).length = (encodeItems is).length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [padAgent_cons, encodeItems_cons, List.length_append, ← ih (fun j hj =>
      h j (List.mem_cons_of_mem _ hj))]
    simp only [encodeItems, List.flatMap_append, List.length_append]
    split
    · simp [Item.encode]
    · simp

theorem stop_mem_padAgent {is : List Item} (h : Item.stop ∈ padAgent is) : Item.stop ∈ is := by
  simp only [padAgent, List.mem_flatMap] at h
  obtain ⟨j, hj, hij⟩ := h
  split at hij
  · exact absurd (List.eq_of_mem_replicate hij) (by decide)
  · rw [List.mem_singleton] at hij
    subst hij
    exact hj

theorem padAgent_wf {is : List Item} (h : ∀ i ∈ is, i = .stop ∨ i.WF) :
    ∀ i ∈ padAgent is, i = .stop ∨ i.WF := by
  intro i hi
  simp only [padAgent, List.mem_flatMap] at hi
  obtain ⟨j, hj, hij⟩ := hi
  split at hij
  · rw [List.eq_of_mem_replicate hij]
    exact .inr trivial
  · rw [List.mem_singleton] at hij
    subst hij
    exact h i hj

/-- The options octets `bs` of a reply, whose walk read `is`, with every option 82 replaced by PAD
octets (`padAgent`) and the octets after END kept. -/
def stripAgent (is : List Item) (bs : Bytes) : Bytes :=
  encodeItems (padAgent is) ++ bs.drop (encodeItems is).length

/-- `stripAgent` keeps the size of the options octets, its walk reads the server's options with every
option 82 replaced by PAD, and options without option 82 are left unchanged. -/
theorem stripAgent_spec {bs : Bytes} {is : List Item} {e : Bool} (hw : walk bs = .ok is e) :
    walk (stripAgent is bs) = .ok (padAgent is) e ∧ (stripAgent is bs).length = bs.length ∧
      (hasCode optAgent is = false → stripAgent is bs = bs) := by
  obtain ⟨rest, hr, he⟩ := walk_prefix hw
  have hdrop : bs.drop (encodeItems is).length = rest := by
    rw [hr]
    simp
  have hwf : ∀ i ∈ is, i = .stop ∨ i.WF := by
    have := walk_wf bs
    rw [hw] at this
    exact this
  have hend := walk_endLast bs
  rw [hw] at hend
  refine ⟨?_, ?_, ?_⟩
  · unfold stripAgent
    rw [hdrop]
    cases e with
    | true =>
      obtain ⟨pre, hp, rfl⟩ := hend
      have hpre : ∀ i ∈ padAgent pre, i.WF := by
        intro i hi
        rcases padAgent_wf (fun j hj => hwf j (List.mem_append_left _ hj)) i hi with rfl | h
        · exact absurd (stop_mem_padAgent hi) hp
        · exact h
      have h1 : padAgent (pre ++ [.stop]) = padAgent pre ++ [.stop] := by
        rw [padAgent_append]
        simp [padAgent, Item.code?]
      have h2 : encodeItems (padAgent pre ++ [.stop]) ++ rest =
          encodeItems (padAgent pre) ++ optEnd :: rest := by
        simp [encodeItems, Item.encode]
      rw [h1, h2]
      exact walk_encodeItems _ rest hpre
    | false =>
      have hrest : rest = [] := he rfl
      subst hrest
      have hend' : Item.stop ∉ is := hend
      rw [List.append_nil]
      apply walk_encodeItems_noEnd
      intro i hi
      rcases padAgent_wf hwf i hi with rfl | h
      · exact absurd (stop_mem_padAgent hi) hend'
      · exact h
  · unfold stripAgent
    rw [hdrop, List.length_append, encodeItems_padAgent_length hwf, hr, List.length_append]
  · intro hn
    unfold stripAgent
    rw [padAgent_eq_self hn, hdrop, ← hr]

/-- The packet a relay sends for a received BOOTREPLY: UDP destination port `udpDst`, header `h`
and `optBytes`, the octets of the options field after the magic cookie. It is relayed only when sent
to BOOTPS (`relayAcceptsPort`, RFC 1542 §4.1; the server sends it "to the 'DHCP server' port on the
BOOTP relay agent", RFC 2131 §4.1), when the header has the widths of RFC 2131 Table 1
(`Header.wf`), when its options octets walk (else the agent cannot remove option 82, RFC 3046 §2.1),
and when `replyVerdict` relays it on the walked options, to the destination it chooses, with the
header unchanged (RFC 1542 §4.1.2: "All BOOTP fields MUST be preserved intact. The relay agent MUST
NOT modify any BOOTP field of the BOOTREPLY message when relaying it to the client"). The options
octets keep their size, every option 82 replaced by PAD (`stripAgent`); options in overloaded
`sname` and `file` fields are left alone (RFC 3046 §2.1: the agent "SHALL NOT parse or remove Relay
Agent Information options that may appear in the sname or file fields of a server-to-client
packet"). -/
def relayReply (cfg : RelayCfg) (llBroadcast src : Bytes) (udpDst : Nat) (ipsec : Bool)
    (h : Header) (optBytes : Bytes) : Option (ReplyOut × Header × Bytes) :=
  if !relayAcceptsPort udpDst || !h.wf then none
  else match walk optBytes with
    | .malformed _ => none
    | .ok is _ =>
      match replyVerdict cfg llBroadcast src ipsec h is with
      | .relay out _ => some (out, h, stripAgent is optBytes)
      | _ => none

/-- A relayed reply was sent to BOOTPS with a header of RFC 2131 Table 1's widths, carries that
header unchanged, and goes where `replyVerdict` says. Its options octets have the received size;
read back by `walk`, they hold no option 82, and apart from PAD they are the server's other options
in order (`replyOptions`); options without option 82 are relayed unchanged. -/
theorem relayReply_header {cfg : RelayCfg} {llBroadcast src : Bytes} {udpDst : Nat} {ipsec : Bool}
    {h : Header} {optBytes : Bytes} {out : ReplyOut} {h' : Header} {os : Bytes}
    (hr : relayReply cfg llBroadcast src udpDst ipsec h optBytes = some (out, h', os)) :
    udpDst = portServer ∧ h.wf = true ∧ h' = h ∧ os.length = optBytes.length ∧
      ∃ is e, walk optBytes = .ok is e ∧
        replyVerdict cfg llBroadcast src ipsec h is = .relay out (replyOptions is) ∧
        walk os = .ok (padAgent is) e ∧ (∀ i ∈ (walk os).items, i.code? ≠ some optAgent) ∧
        (padAgent is).filter (fun i => !decide (i = .pad)) =
          (replyOptions is).filter (fun i => !decide (i = .pad)) ∧
        (hasCode optAgent is = false → os = optBytes) := by
  unfold relayReply at hr
  split at hr
  · simp at hr
  · rename_i hcond
    have hp : relayAcceptsPort udpDst = true := by
      revert hcond
      cases relayAcceptsPort udpDst <;> simp
    have hwfh : h.wf = true := by
      revert hcond
      cases h.wf <;> simp
    have hport : udpDst = portServer := by simpa [relayAcceptsPort] using hp
    cases hw : walk optBytes with
    | malformed _ => simp [hw] at hr
    | ok is e =>
      simp only [hw] at hr
      generalize hv : replyVerdict cfg llBroadcast src ipsec h is = v at hr
      match v, hv, hr with
      | .relay o os', hv, hr =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        have hopts := (replyVerdict_relay hv).2.2.2.2.2.2.2.2.1
        subst hopts
        obtain ⟨hwire, hlen, hsame⟩ := stripAgent_spec hw
        refine ⟨hport, hwfh, rfl, hlen, is, e, rfl, hv, hwire, ?_, padAgent_filter is, hsame⟩
        rw [hwire]
        exact padAgent_no_agent is
      | .discard, _, hr => simp at hr
      | .notRelayed, _, hr => simp at hr

end DhcpRelay.Dhcp.Spec
