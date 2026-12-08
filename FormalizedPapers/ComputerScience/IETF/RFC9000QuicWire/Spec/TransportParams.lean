/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Spec.Frames
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Prelude

/-!
# RFC 9000 §18: transport parameters, with the §7.3, §7.4 and §4.6 checks

The sequence of (identifier, length, value) tuples of Figures 20 and 21, and the
checks a receiver applies to the parameters of §18.2, as Boolean validity predicates.
Each violation below is a connection error. The clause-named code is
TRANSPORT_PARAMETER_ERROR, and §7.3 also names PROTOCOL_VIOLATION for a
retry_source_connection_id present or absent against the Retry rule and for connection
ID mismatches; §11's generic substitutes are outside these predicates:

- §7.4: "An endpoint MUST treat receipt of a transport parameter with an invalid value
  as a connection error"; an integer parameter's value is one variable-length integer
  (§18.2), so a value with bytes left over is invalid;
- §7.4: duplicates SHOULD be treated as an error (the only SHOULD here);
- §18.2 bounds: max_udp_payload_size ≥ 1200, ack_delay_exponent ≤ 20,
  max_ack_delay < 2^14, active_connection_id_limit ≥ 2, disable_active_migration is
  zero-length, stateless_reset_token is 16 bytes; §4.6: initial_max_streams_* ≤ 2^60;
- §17.2: a version 1 connection ID is at most 20 bytes ("In QUIC version 1, this value
  MUST NOT exceed 20 bytes"), so a parameter whose value is a connection ID is invalid
  when longer;
- §18.2: a server MUST reject the server-only parameters from a client;
- §7.3: initial_source_connection_id from both sides, original_destination_connection_id
  from the server, and retry_source_connection_id exactly when a Retry was received,
  each equal to the connection ID it authenticates.

Parameters with unknown identifiers are ignored (§7.4.2).
-/

namespace Quic.Spec

/-- A transport parameter: identifier and value bytes (Figure 21). -/
structure TP where
  /-- The parameter identifier. -/
  id : Nat
  /-- The value octets. -/
  value : List UInt8
  deriving DecidableEq, Repr

theorem split_rest_length {n : Nat} {bs taken rest : List UInt8}
    (h : EdenNfs.split? n bs = some (taken, rest)) : rest.length ≤ bs.length := by
  obtain ⟨-, -, rfl⟩ := split?_eq_some_iff.1 h
  rw [List.length_drop]; exact Nat.sub_le _ _

/-- Figures 20 and 21 with a step bound: each tuple consumes at least two bytes, so
`parseTPs` passes the length of the extension and the bound never cuts a parse short
(`parseTPsFuel_stable`). -/
def parseTPsFuel : Nat → List UInt8 → Option (List TP)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs@(_ :: _) =>
    match readVarint bs with
    | none => none
    | some (id, bs1) =>
      match readVarint bs1 with
      | none => none
      | some (len, bs2) =>
        match EdenNfs.split? len bs2 with
        | none => none
        | some (value, bs3) => (parseTPsFuel fuel bs3).map (⟨id, value⟩ :: ·)

/-- Figures 20 and 21: the parameters in order, or `none` if a tuple runs past the end
of the extension. -/
def parseTPs (bs : List UInt8) : Option (List TP) := parseTPsFuel bs.length bs

theorem parseTPsFuel_stable : ∀ (n m : Nat) (bs : List UInt8),
    bs.length ≤ n → bs.length ≤ m → parseTPsFuel n bs = parseTPsFuel m bs := by
  intro n
  induction n with
  | zero =>
    intro m bs hn _
    match bs, hn with
    | [], _ => cases m <;> rfl
  | succ n ih =>
    intro m bs hn hm
    match bs, m, hm with
    | [], m, _ => cases m <;> rfl
    | b :: bs, 0, hm => simp at hm
    | b :: bs, m + 1, hm =>
      simp only [parseTPsFuel]
      cases h1 : readVarint (b :: bs) with
      | none => rfl
      | some p1 =>
        obtain ⟨id, bs1⟩ := p1
        have l1 := readVarint_length h1
        simp only []
        cases h2 : readVarint bs1 with
        | none => rfl
        | some p2 =>
          obtain ⟨len, bs2⟩ := p2
          have l2 := readVarint_length h2
          simp only []
          cases h3 : EdenNfs.split? len bs2 with
          | none => rfl
          | some p3 =>
            obtain ⟨value, bs3⟩ := p3
            have l3 := split_rest_length h3
            simp only []
            simp only [List.length_cons] at l1 hn hm
            rw [ih m bs3 (by omega_nc) (by omega_nc)]

/-- The value of the first parameter with this identifier. -/
def lookup (ps : List TP) (id : Nat) : Option (List UInt8) :=
  (ps.find? (·.id == id)).map (·.value)

/-- The integer value of a parameter: `some none` if absent, `some (some n)` if the value
is exactly one variable-length integer, `none` (invalid) otherwise. -/
def intParam (L : Nat → Option (List UInt8)) (id : Nat) : Option (Option Nat) :=
  match L id with
  | none => some none
  | some v =>
    match readVarint v with
    | some (n, []) => some (some n)
    | _ => none

/-- The value of an integer parameter, or its §18.2 default otherwise. `valuesValid`
rejects an invalid integer value before any bound uses this. -/
def intOr (L : Nat → Option (List UInt8)) (id default : Nat) : Nat :=
  match intParam L id with
  | some (some n) => n
  | _ => default

/-- §18.2 parameters with integer values: max_idle_timeout, max_udp_payload_size,
initial_max_data, the three initial_max_stream_data parameters, the two
initial_max_streams parameters, ack_delay_exponent, max_ack_delay,
active_connection_id_limit. -/
def integerIds : List Nat := [0x01, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0e]

/-- §18.2: original_destination_connection_id, stateless_reset_token, preferred_address,
retry_source_connection_id. -/
def serverOnlyIds : List Nat := [0x00, 0x02, 0x0d, 0x10]

/-- §18.2 parameters whose value is a connection ID: original_destination_connection_id,
initial_source_connection_id, retry_source_connection_id. -/
def connIdIds : List Nat := [0x00, 0x0f, 0x10]

/-- The value checks both endpoints apply, over the parameter lookup. -/
def valuesValid (L : Nat → Option (List UInt8)) : Bool :=
  integerIds.all (fun id => (intParam L id).isSome) &&
  decide (intOr L 0x03 65527 ≥ 1200) &&
  decide (intOr L 0x0a 3 ≤ 20) &&
  decide (intOr L 0x0b 25 < 2 ^ 14) &&
  decide (intOr L 0x0e 2 ≥ 2) &&
  decide (intOr L 0x08 0 ≤ maxStreamsLimit) &&
  decide (intOr L 0x09 0 ≤ maxStreamsLimit) &&
  (L 0x0c).all (·.isEmpty) &&
  connIdIds.all (fun id => (L id).all (·.length ≤ 20))

/-- A server's checks on the client's parameters; `clientScid` is the Source
Connection ID of the client's first Initial packet. -/
def serverValid (L : Nat → Option (List UInt8)) (clientScid : List UInt8) : Bool :=
  valuesValid L &&
  serverOnlyIds.all (fun id => (L id).isNone) &&
  decide (L 0x0f = some clientScid)

/-- A client's checks on the server's parameters: `serverScid` is the Source Connection
ID of the server's Initial, `odcid` the Destination Connection ID of the client's first
Initial, `retryScid` the Source Connection ID of the Retry the client processed (each a
version 1 connection ID, at most 20 bytes). -/
def clientValid (L : Nat → Option (List UInt8)) (serverScid odcid : List UInt8)
    (retryScid : Option (List UInt8)) : Bool :=
  valuesValid L &&
  (L 0x02).all (·.length == 16) &&
  decide (L 0x0f = some serverScid) &&
  decide (L 0x00 = some odcid) &&
  decide (L 0x10 = retryScid)

/-- A received extension: parse, reject duplicates, then check the values. -/
def acceptsAsServer (bs : List UInt8) (clientScid : List UInt8) : Bool :=
  match parseTPs bs with
  | none => false
  | some ps => (ps.map (·.id)).Nodup && serverValid (lookup ps) clientScid

end Quic.Spec
