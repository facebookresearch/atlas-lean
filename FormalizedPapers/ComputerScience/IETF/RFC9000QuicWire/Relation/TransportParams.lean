/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Spec.TransportParams
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Prelude
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Model.TransportParameters
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.Varint

/-!
# mvfst transport parameter handling against RFC 9000 §18, §7.3, §7.4

1. `decodeVarintParamsLoop_eq`: mvfst's loop reads exactly the §18 tuples.
2. `findParameter_removeDuplicateParams`: on an extension without duplicate
   identifiers, `removeDuplicateParams` changes no lookup, for every order `std::sort`
   may produce.
3. `processClientInitialParams_eq`, `processServerInitialParams_ok_iff`: on
   parameter lookups outside the divergences (every integer value one variable-length
   integer, no server-only parameter from a client, no mvfst extension parameter, a
   zero-length disable_active_migration, and on the client a correct
   retry_source_connection_id and a nonzero max_udp_payload_size), with QUIC version 1
   connection IDs of at most 20 bytes (§17.2), mvfst's checks accept exactly what §18.2,
   §7.3 and §4.6 accept. The server rejects with
   TRANSPORT_PARAMETER_ERROR; the client's statement is about acceptance only, since its
   rejection code can be STREAM_LIMIT_ERROR (`client_maxStreams_code`).

The divergences themselves are kernel-checked in `QuicWireTest.TransportParams`.
-/

namespace Quic.Relation

open Quic.Mvfst Quic.Spec

/-! ## 1. Parsing -/

/-- The model's form of a parameter. -/
def toModel (p : TP) : TransportParameter := ⟨p.id, p.value⟩

theorem decodeVarintParamsLoop_eq : ∀ (n : Nat) (c : List UInt8),
    decodeVarintParamsLoop n c = (parseTPsFuel n c).map (·.map toModel) := by
  intro n
  induction n with
  | zero => intro c; cases c <;> rfl
  | succ n ih =>
    intro c
    cases c with
    | nil => rfl
    | cons b c =>
      simp only [decodeVarintParamsLoop, parseTPsFuel]
      rw [decodeQuicInteger_eq_readVarint]
      cases h1 : readVarint (b :: c) with
      | none => rfl
      | some p1 =>
        obtain ⟨id, c1⟩ := p1
        have hid := toNat_ofNat_of_readVarint h1
        simp only [Option.map_some]
        rw [decodeQuicInteger_eq_readVarint]
        cases h2 : readVarint c1 with
        | none => rfl
        | some p2 =>
          obtain ⟨len, c2⟩ := p2
          have hlen := toNat_ofNat_of_readVarint h2
          simp only [Option.map_some, hlen, hid, EdenNfs.split?]
          by_cases hs : c2.length < len
          · simp [hs, show ¬ len ≤ c2.length by omega]
          · simp only [hs, show len ≤ c2.length by omega, ite_true, ite_false, ih, Option.map_map]
            cases parseTPsFuel n (c2.drop len) <;> rfl

theorem decodeVarintParams_eq (sort : List TransportParameter → List TransportParameter)
    (c : List UInt8) :
    decodeVarintParams sort c = (parseTPs c).map fun ps => removeDuplicateParams sort (ps.map toModel) := by
  unfold decodeVarintParams parseTPs
  rw [decodeVarintParamsLoop_eq, Option.map_map]
  rfl

/-! ## 2. Deduplication -/

/-- A possible result of `std::sort` by identifier: a permutation, in order. -/
def IsSortById (sort : List TransportParameter → List TransportParameter) : Prop :=
  ∀ ps, (sort ps).Perm ps ∧ (sort ps).Pairwise (·.parameter ≤ ·.parameter)

/-- No two parameters share an identifier. -/
def DistinctIds (ps : List TransportParameter) : Prop := ps.Pairwise (·.parameter ≠ ·.parameter)

theorem dedupAdjacent_of_distinct : ∀ {ps : List TransportParameter},
    DistinctIds ps → dedupAdjacent ps = ps
  | [], _ => rfl
  | p :: ps, h => by
    have hrest : DistinctIds ps := (List.pairwise_cons.1 h).2
    have ih := dedupAdjacent_of_distinct hrest
    simp only [dedupAdjacent, ih]
    cases ps with
    | nil => rfl
    | cons q qs =>
      have hpq : p.parameter ≠ q.parameter := (List.pairwise_cons.1 h).1 q (by simp)
      simp [hpq]

theorem distinct_perm {ps qs : List TransportParameter} (hp : ps.Perm qs)
    (h : DistinctIds qs) : DistinctIds ps :=
  (hp.pairwise_iff (fun {_ _} hne heq => hne heq.symm)).2 h

theorem find?_eq_of_distinct : ∀ {ps : List TransportParameter} {x : TransportParameter}
    (id : Nat), DistinctIds ps → x ∈ ps → x.parameter = id →
      ps.find? (·.parameter == id) = some x
  | [], _, _, _, hx, _ => by simp at hx
  | p :: ps, x, id, h, hx, hid => by
    rw [List.find?_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [show (x.parameter == id) = true from beq_iff_eq.2 hid]
    · have hne : p.parameter ≠ id := by
        rw [← hid]; exact (List.pairwise_cons.1 h).1 x hx
      have hb : (p.parameter == id) = false := beq_false_of_ne hne
      rw [hb]
      exact find?_eq_of_distinct id (List.pairwise_cons.1 h).2 hx hid

theorem findParameter_perm {ps qs : List TransportParameter} (hp : ps.Perm qs)
    (h : DistinctIds qs) (id : Nat) : findParameter ps id = findParameter qs id := by
  unfold findParameter
  cases hq : qs.find? (·.parameter == id) with
  | some x =>
    have hx : x ∈ qs := List.mem_of_find?_eq_some hq
    have hxid : x.parameter = id := by simpa using List.find?_some hq
    rw [find?_eq_of_distinct id (distinct_perm hp h) (hp.mem_iff.2 hx) hxid]
  | none =>
    cases hpq : ps.find? (·.parameter == id) with
    | none => rfl
    | some x =>
      have hx : x ∈ ps := List.mem_of_find?_eq_some hpq
      have hxid : x.parameter = id := by simpa using List.find?_some hpq
      rw [find?_eq_of_distinct id h (hp.mem_iff.1 hx) hxid] at hq
      contradiction

/-- Without duplicate identifiers, `removeDuplicateParams` changes no lookup, whatever
order `std::sort` produces. -/
theorem findParameter_removeDuplicateParams {sort : List TransportParameter → List TransportParameter}
    (hsort : IsSortById sort) {ps : List TransportParameter} (h : DistinctIds ps) (id : Nat) :
    findParameter (removeDuplicateParams sort ps) id = findParameter ps id := by
  unfold removeDuplicateParams
  have hp := (hsort ps).1
  rw [dedupAdjacent_of_distinct (distinct_perm hp h), findParameter_perm hp h]

theorem findParameter_map_toModel (ps : List TP) (id : Nat) :
    findParameter (ps.map toModel) id = lookup ps id := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold findParameter lookup at *
    simp only [List.map_cons, List.find?_cons, toModel]
    cases p.id == id <;> simp_all

/-! ## 3. Validation -/

theorem getInt_of_intParam {L : Lookup} {id : Nat} {x : Option Nat}
    (h : intParam L id = some x) :
    getIntegerParameter L id = .ok (x.map UInt64.ofNat) ∧ x.all (· < 2 ^ 62) := by
  unfold intParam at h
  unfold getIntegerParameter
  cases hL : L id with
  | none => rw [hL] at h; simp at h; subst h; simp
  | some v =>
    rw [hL] at h
    simp only at h
    simp only []
    rw [decodeQuicInteger_eq_readVarint]
    cases hr : readVarint v with
    | none => rw [hr] at h; simp at h
    | some r =>
      obtain ⟨n, rest⟩ := r
      rw [hr] at h
      cases rest with
      | cons _ _ => simp at h
      | nil =>
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, by simpa using readVarint_lt hr⟩

theorem getInt_none {L : Lookup} {id : Nat} (h : L id = none) :
    getIntegerParameter L id = .ok none := by
  unfold getIntegerParameter; rw [h]

theorem intOr_of_intParam {L : Lookup} {id d : Nat} {x : Option Nat}
    (h : intParam L id = some x) : intOr L id d = x.getD d := by
  unfold intOr; rw [h]; cases x <;> rfl

private theorem ofNat_lt_ofNat {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    UInt64.ofNat a < UInt64.ofNat b ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega_nc), Nat.mod_eq_of_lt (by omega_nc)]

theorem below_eq (x : Option Nat) (hx : x.all (· < 2 ^ 62)) (B : UInt64) (b d : Nat)
    (hB : B.toNat = b) (hd : b ≤ d) : below (x.map UInt64.ofNat) B = !decide (x.getD d ≥ b) := by
  cases x with
  | none => simp [below]; omega_nc
  | some n =>
    simp only [Option.all_some, decide_eq_true_eq] at hx
    simp only [below, Option.map_some, Option.any_some, Option.getD_some,
      UInt64.lt_iff_toNat_lt, hB, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega_nc)]
    by_cases h : n < b <;> simp [h] <;> omega_nc

theorem above_eq (x : Option Nat) (hx : x.all (· < 2 ^ 62)) (B : UInt64) (b d : Nat)
    (hB : B.toNat = b) (hd : d ≤ b) : above (x.map UInt64.ofNat) B = !decide (x.getD d ≤ b) := by
  cases x with
  | none => simp [above]; omega_nc
  | some n =>
    simp only [Option.all_some, decide_eq_true_eq] at hx
    simp only [above, Option.map_some, Option.any_some, Option.getD_some, GT.gt,
      UInt64.lt_iff_toNat_lt, hB, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega_nc)]
    by_cases h : b < n <;> simp [h] <;> omega_nc

theorem maxAckDelay_eq (x : Option Nat) (hx : x.all (· < 2 ^ 62)) :
    (x.map UInt64.ofNat).any (· ≥ (1 : UInt64) <<< 14) = !decide (x.getD 25 < 2 ^ 14) := by
  cases x with
  | none => decide
  | some n =>
    simp only [Option.all_some, decide_eq_true_eq] at hx
    have h14 : ((1 : UInt64) <<< 14).toNat = 2 ^ 14 := by decide
    simp only [Option.map_some, Option.any_some, Option.getD_some, GE.ge,
      UInt64.le_iff_toNat_le, h14, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega_nc)]
    by_cases h : n < 2 ^ 14 <;> simp [h] <;> omega_nc

theorem setMaxLocalStreams_eq (x : Option Nat) (hx : x.all (· < 2 ^ 62)) :
    (setMaxLocalStreams (x.map UInt64.ofNat)).toBool = decide (x.getD 0 ≤ maxStreamsLimit) := by
  have : ((1 : UInt64) <<< 60) = UInt64.ofNat maxStreamsLimit := by decide
  unfold setMaxLocalStreams
  rw [this]
  cases x with
  | none => decide
  | some n =>
    simp only [Option.all_some, decide_eq_true_eq] at hx
    simp only [Option.map_some, Option.getD_some, GT.gt]
    by_cases h : maxStreamsLimit < n
    · simp [(ofNat_lt_ofNat (by decide) hx).2 h, Except.toBool]; omega_nc
    · have : ¬UInt64.ofNat maxStreamsLimit < UInt64.ofNat n :=
        fun h' => h ((ofNat_lt_ofNat (by decide) hx).1 h')
      simp [this, Except.toBool]; omega_nc

-- The proof's `simp only` runs on several goals at once, so per-goal unused arguments are expected.
set_option linter.unusedSimpArgs false in
/-- The server's checks on the client's parameters (§18.2, §7.3, §7.4, §4.6): on every
lookup without the divergent inputs, mvfst accepts exactly what `serverValid` accepts
and otherwise closes with TRANSPORT_PARAMETER_ERROR. Excluded: integer values with
trailing bytes, server-only parameters, mvfst extension parameters, and a nonempty
disable_active_migration (each a divergence witnessed in `QuicWireTest`). The client's
connection ID is at most 20 bytes, as §17.2 requires in version 1. -/
theorem processClientInitialParams_eq (L : Lookup) (cid : List UInt8) (hcid : cid.length ≤ 20)
    (hint : ∀ id ∈ integerIds, (intParam L id).isSome)
    (hso : ∀ id ∈ serverOnlyIds, L id = none)
    (hext : ∀ id ∈ extensionIds, L id = none)
    (hdm : (L 0x0c).all (·.isEmpty) = true) :
    processClientInitialParams L true cid =
      if serverValid L cid then .ok () else .error .TRANSPORT_PARAMETER_ERROR := by
  have gi : ∀ id ∈ integerIds, ∃ x, intParam L id = some x :=
    fun id h => Option.isSome_iff_exists.1 (hint id h)
  obtain ⟨x01, h01⟩ := gi 0x01 (by decide)
  obtain ⟨x03, h03⟩ := gi 0x03 (by decide)
  obtain ⟨x04, h04⟩ := gi 0x04 (by decide)
  obtain ⟨x05, h05⟩ := gi 0x05 (by decide)
  obtain ⟨x06, h06⟩ := gi 0x06 (by decide)
  obtain ⟨x07, h07⟩ := gi 0x07 (by decide)
  obtain ⟨x08, h08⟩ := gi 0x08 (by decide)
  obtain ⟨x09, h09⟩ := gi 0x09 (by decide)
  obtain ⟨x0a, h0a⟩ := gi 0x0a (by decide)
  obtain ⟨x0b, h0b⟩ := gi 0x0b (by decide)
  obtain ⟨x0e, h0e⟩ := gi 0x0e (by decide)
  have above_none : ∀ b, above none b = false := fun _ => rfl
  have ext : ∀ id ∈ extensionIds, getIntegerParameter L id = .ok none :=
    fun id h => getInt_none (hext id h)
  simp only [processClientInitialParams, getReliableStreamResetParameter, getConnIdParameter,
    (getInt_of_intParam h01).1, (getInt_of_intParam h03).1, (getInt_of_intParam h04).1,
    (getInt_of_intParam h05).1, (getInt_of_intParam h06).1, (getInt_of_intParam h07).1,
    (getInt_of_intParam h08).1, (getInt_of_intParam h09).1, (getInt_of_intParam h0a).1,
    (getInt_of_intParam h0b).1, (getInt_of_intParam h0e).1,
    getInt_none (hso 0x00 (by decide)), getInt_none (hso 0x02 (by decide)),
    getInt_none (hso 0x0d (by decide)), getInt_none (hso 0x10 (by decide)),
    ext minAckDelayId (by decide), ext maxDatagramFrameSizeId (by decide),
    ext ackReceiveTimestampsEnabledId (by decide), ext maxReceiveTimestampsPerAckId (by decide),
    ext receiveTimestampsExponentId (by decide), ext extendedAckFeaturesId (by decide),
    ext timestampFrameSupportedId (by decide), ext timestampFrameTimestampExponentId (by decide),
    ext draft02MaxReceiveTimestampsPerAckId (by decide), ext draft02ReceiveTimestampsExponentId (by decide),
    ext knobFramesSupportedId (by decide), ext quicExperimentId (by decide),
    hext 0x1d (by decide), hext 0x17f7586d2cb571 (by decide),
    bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, nonzero,
    below_eq x0e (getInt_of_intParam h0e).2 2 2 2 (by decide) (by decide),
    below_eq x03 (getInt_of_intParam h03).2 1200 1200 65527 (by decide) (by decide),
    above_eq x0a (getInt_of_intParam h0a).2 20 20 3 (by decide) (by decide),
    maxAckDelay_eq x0b (getInt_of_intParam h0b).2,
    setMaxLocalStreams_eq x08 (getInt_of_intParam h08).2,
    setMaxLocalStreams_eq x09 (getInt_of_intParam h09).2,
    above_none, Option.any_none, transportParameterError, Option.getD_none, ite_true, serverValid, valuesValid,
    integerIds, serverOnlyIds, List.all_cons, List.all_nil, h01, h03, h04, h05, h06, h07,
    h08, h09, h0a, h0b, h0e, intOr_of_intParam h03, intOr_of_intParam h0a,
    intOr_of_intParam h0b, intOr_of_intParam h0e, intOr_of_intParam h08,
    intOr_of_intParam h09, hdm, hso 0x00 (by decide), hso 0x02 (by decide),
    hso 0x0d (by decide), hso 0x10 (by decide), Option.isSome_some, Option.isNone_none,
    Bool.true_and, Bool.and_true]
  cases h0f : L 15 with
  | none => simp
  | some v =>
    simp only []
    by_cases hv : v.length > 20
    · have : v ≠ cid := by intro h; subst h; omega_nc
      simp [hv, this]
    · simp only [hv, ite_false]
      by_cases hvc : v = cid
      · subst hvc
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.and_true]
        by_cases c1 : x0b.getD 25 < 2 ^ 14 <;>
        by_cases c2 : x0e.getD 2 ≥ 2 <;>
        by_cases c3 : x03.getD 65527 ≥ 1200 <;>
        by_cases c4 : x08.getD 0 ≤ maxStreamsLimit <;>
        by_cases c5 : x09.getD 0 ≤ maxStreamsLimit <;>
        by_cases c6 : x0a.getD 3 ≤ 20 <;>
        simp [c1, c2, c3, c4, c5, c6, connIdIds, h0f, hcid, hso 0x00 (by decide),
          hso 0x10 (by decide)]
      · simp [hvc]

theorem setMaxLocalStreams_eq' (x : Option Nat) (hx : x.all (· < 2 ^ 62)) :
    setMaxLocalStreams (x.map UInt64.ofNat) =
      if x.getD 0 ≤ maxStreamsLimit then .ok () else .error .STREAM_LIMIT_ERROR := by
  have h := setMaxLocalStreams_eq x hx
  unfold setMaxLocalStreams at h ⊢
  by_cases c : x.getD 0 ≤ maxStreamsLimit
  · simp only [c, decide_true] at h; simp only [c, ite_true]
    split at h <;> simp_all [Except.toBool]
  · simp only [c, decide_false] at h; simp only [c, ite_false]
    split at h <;> simp_all [Except.toBool]

theorem packetSize_iff (x : Option Nat) (hx : x.all (· < 2 ^ 62)) (h0 : x ≠ some 0) :
    ((if (x.map UInt64.ofNat).getD 0 = 0 then (1232 : UInt64) else (x.map UInt64.ofNat).getD 0) < 1200)
      ↔ ¬(x.getD 65527 ≥ 1200) := by
  cases x with
  | none => decide
  | some n =>
    simp only [Option.all_some, decide_eq_true_eq] at hx
    have hn : n ≠ 0 := fun h => h0 (by rw [h])
    have hn' : UInt64.ofNat n ≠ 0 := by
      intro h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega_nc)] at this
      exact hn this
    simp only [Option.map_some, Option.getD_some, hn', ite_false, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega_nc)]
    show n < 1200 ↔ ¬n ≥ 1200
    omega_nc

/-- The client's checks on the server's parameters: on every lookup without the
divergent inputs, mvfst accepts exactly what `clientValid` accepts. Excluded besides
the server's exclusions: a retry_source_connection_id that differs from the Retry the
client processed (mvfst never reads it) and max_udp_payload_size 0 (mvfst treats it as
absent). On rejection mvfst's code can be STREAM_LIMIT_ERROR, not
TRANSPORT_PARAMETER_ERROR (`QuicWireTest`). The server's Source Connection ID, the
original Destination Connection ID and the Retry's Source Connection ID are at most 20
bytes, as §17.2 requires of every version 1 connection ID. -/
theorem processServerInitialParams_ok_iff (L : Lookup) (scid odcid : List UInt8)
    (retryScid : Option (List UInt8))
    (hcid : scid.length ≤ 20) (hocid : odcid.length ≤ 20)
    (hint : ∀ id ∈ integerIds, (intParam L id).isSome)
    (hext : ∀ id ∈ extensionIds, L id = none)
    (hrs : L 0x10 = retryScid) (hrcid : retryScid.all (·.length ≤ 20))
    (hps : intParam L 0x03 ≠ some (some 0)) :
    processServerInitialParams L true scid odcid = .ok () ↔
      clientValid L scid odcid retryScid = true := by
  have gi : ∀ id ∈ integerIds, ∃ x, intParam L id = some x :=
    fun id h => Option.isSome_iff_exists.1 (hint id h)
  obtain ⟨x01, h01⟩ := gi 0x01 (by decide)
  obtain ⟨x03, h03⟩ := gi 0x03 (by decide)
  obtain ⟨x04, h04⟩ := gi 0x04 (by decide)
  obtain ⟨x05, h05⟩ := gi 0x05 (by decide)
  obtain ⟨x06, h06⟩ := gi 0x06 (by decide)
  obtain ⟨x07, h07⟩ := gi 0x07 (by decide)
  obtain ⟨x08, h08⟩ := gi 0x08 (by decide)
  obtain ⟨x09, h09⟩ := gi 0x09 (by decide)
  obtain ⟨x0a, h0a⟩ := gi 0x0a (by decide)
  obtain ⟨x0b, h0b⟩ := gi 0x0b (by decide)
  obtain ⟨x0e, h0e⟩ := gi 0x0e (by decide)
  have above_none : ∀ b, above none b = false := fun _ => rfl
  have ext : ∀ id ∈ extensionIds, getIntegerParameter L id = .ok none :=
    fun id h => getInt_none (hext id h)
  have hx03 : x03 ≠ some 0 := by intro h; subst h; exact hps h03
  have hst : getStatelessResetTokenParameter L =
      if (L 2).all (·.length == 16) then .ok (L 2) else .error .TRANSPORT_PARAMETER_ERROR := by
    unfold getStatelessResetTokenParameter transportParameterError
    cases L 2 with
    | none => rfl
    | some v =>
      by_cases hv : v.length = 16
      · have h1 : ¬(v.length ≠ 16) := fun h => h hv
        have h2 : ((some v).all (·.length == 16)) = true := beq_iff_eq.2 hv
        simp only [h1, h2, ite_false, ite_true]
      · have h2 : ((some v).all (·.length == 16)) = false := beq_false_of_ne hv
        simp only [hv, h2, ne_eq, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false]
  have hdm' : (L 12).any (fun x => !x.isEmpty) = !(L 12).all (·.isEmpty) := by
    cases L 12 <;> rfl
  simp only [processServerInitialParams, processServerReceiveTimestampsParams,
    getReliableStreamResetParameter, getConnIdParameter, hst, hdm',
    (getInt_of_intParam h01).1, (getInt_of_intParam h03).1, (getInt_of_intParam h04).1,
    (getInt_of_intParam h05).1, (getInt_of_intParam h06).1, (getInt_of_intParam h07).1,
    (getInt_of_intParam h08).1, (getInt_of_intParam h09).1, (getInt_of_intParam h0a).1,
    (getInt_of_intParam h0b).1, (getInt_of_intParam h0e).1,
    ext minAckDelayId (by decide), ext maxDatagramFrameSizeId (by decide),
    ext ackReceiveTimestampsEnabledId (by decide), ext maxReceiveTimestampsPerAckId (by decide),
    ext receiveTimestampsExponentId (by decide), ext extendedAckFeaturesId (by decide),
    ext timestampFrameSupportedId (by decide), ext timestampFrameTimestampExponentId (by decide),
    ext draft02MaxReceiveTimestampsPerAckId (by decide), ext draft02ReceiveTimestampsExponentId (by decide),
    ext knobFramesSupportedId (by decide),
    hext 0x1d (by decide), hext 0x17f7586d2cb571 (by decide),
    bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
    below_eq x0e (getInt_of_intParam h0e).2 2 2 2 (by decide) (by decide),
    above_eq x0a (getInt_of_intParam h0a).2 20 20 3 (by decide) (by decide),
    maxAckDelay_eq x0b (getInt_of_intParam h0b).2,
    above_none, Option.any_none, Option.getD_none, ite_true, transportParameterError,
    clientValid, valuesValid, integerIds, List.all_cons, List.all_nil, h01, h03, h04, h05, h06,
    h07, h08, h09, h0a, h0b, h0e, intOr_of_intParam h03, intOr_of_intParam h0a,
    intOr_of_intParam h0b, intOr_of_intParam h0e, intOr_of_intParam h08,
    intOr_of_intParam h09, hrs, Option.isSome_some, Bool.true_and, Bool.and_true,
    packetSize_iff x03 (getInt_of_intParam h03).2 hx03,
    setMaxLocalStreams_eq' x08 (getInt_of_intParam h08).2,
    setMaxLocalStreams_eq' x09 (getInt_of_intParam h09).2]
  have k1 : ∀ v : List UInt8, v.length > 20 → v ≠ scid := fun v h e => by subst e; omega_nc
  have k2 : ∀ v : List UInt8, v.length > 20 → v ≠ odcid := fun v h e => by subst e; omega_nc
  by_cases b2 : (L 2).all (·.length == 16) = true
  case neg => simp [b2]
  by_cases b12 : (L 12).all (·.isEmpty) = true
  case neg =>
    obtain ⟨v, hv, hne⟩ : ∃ v, L 12 = some v ∧ v ≠ [] := by
      cases h : L 12 with
      | none => simp [h] at b12
      | some v => exact ⟨v, rfl, by intro e; subst e; simp [h] at b12⟩
    simp [b2, hv, hne]
  simp only [b2, b12, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  cases h15 : L 15 with
  | none => cases L 0 <;> simp <;> split <;> simp
  | some v15 =>
    by_cases hv15 : v15 = scid
    case neg =>
      by_cases hl : v15.length > 20 <;> simp [hl, hv15] <;> cases L 0 <;> simp <;> split <;> simp
    subst hv15
    cases h0 : L 0 with
    | none => simp; split <;> simp
    | some v0 =>
      by_cases hv0 : v0 = odcid
      case neg =>
        by_cases hl : v0.length > 20 <;> simp [hl, hv0] <;> split <;> simp
      subst hv0
      have nl15 : ¬20 < v15.length := by omega_nc
      have nl0 : ¬20 < v0.length := by omega_nc
      simp only [nl15, nl0, ite_false]
      by_cases c1 : x0b.getD 25 < 2 ^ 14 <;>
      by_cases c2 : x0e.getD 2 ≥ 2 <;>
      by_cases c3 : x03.getD 65527 ≥ 1200 <;>
      by_cases c4 : x08.getD 0 ≤ maxStreamsLimit <;>
      by_cases c5 : x09.getD 0 ≤ maxStreamsLimit <;>
      by_cases c6 : x0a.getD 3 ≤ 20 <;>
      simp [c1, c2, c3, c4, c5, c6, connIdIds, h15, h0, hrs, hcid, hocid, hrcid]

/-- End to end on the server: for an extension whose parameters have distinct
identifiers and none of the divergent inputs, mvfst (with any order `std::sort`
produces) accepts exactly when the RFC reading accepts, and otherwise closes with
TRANSPORT_PARAMETER_ERROR. -/
theorem server_extension_eq {sort : List TransportParameter → List TransportParameter}
    (hsort : IsSortById sort) (bs cid : List UInt8) (ps : List TP) (hp : parseTPs bs = some ps)
    (hd : (ps.map (·.id)).Nodup) (hcid : cid.length ≤ 20)
    (hint : ∀ id ∈ integerIds, (intParam (lookup ps) id).isSome)
    (hso : ∀ id ∈ serverOnlyIds, lookup ps id = none)
    (hext : ∀ id ∈ extensionIds, lookup ps id = none)
    (hdm : (lookup ps 0x0c).all (·.isEmpty) = true) :
    (decodeVarintParams sort bs).map (fun qs => processClientInitialParams (findParameter qs) true cid)
      = some (if acceptsAsServer bs cid then .ok () else .error .TRANSPORT_PARAMETER_ERROR) := by
  have hdist : DistinctIds (ps.map toModel) := by
    unfold DistinctIds
    rw [List.pairwise_map]
    have h := hd
    unfold List.Nodup at h
    rw [List.pairwise_map] at h
    exact h
  have hL : findParameter (removeDuplicateParams sort (ps.map toModel)) = lookup ps := by
    funext id
    rw [findParameter_removeDuplicateParams hsort hdist, findParameter_map_toModel]
  rw [decodeVarintParams_eq, hp]
  simp only [Option.map_some, hL, processClientInitialParams_eq (lookup ps) cid hcid hint hso hext hdm]
  unfold acceptsAsServer
  rw [hp]
  simp [hd]

end Quic.Relation
