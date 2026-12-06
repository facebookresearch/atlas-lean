/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7911BgpAddPath.Bytes

/-!
# NLRI encodings

Executable reading of the NLRI field formats this development covers. Section numbers refer
to:

* RFC 4271 §4.3 and RFC 7606 §5.3: `<Length, Prefix>` tuples and when the field is
  syntactically incorrect;
* RFC 7911 §3: with ADD-PATH in use for an AFI/SAFI and direction, a four-octet Path
  Identifier precedes each NLRI;
* RFC 8277 §2.2: labeled NLRI without the Multiple Labels Capability: one 3-octet label
  field (20-bit Label, 3-bit Rsrv, S bit) between Length and Prefix, with Length counting
  the label bits; Rsrv and S "MUST be ignored on reception"; and "a four-octet path
  identifier ... is part of the NLRI and precedes the Length field";
* RFC 8277 §2.4: labeled withdrawals, whose 3-octet Compatibility field "MUST be ignored"
  on reception and "SHOULD be set to 0x800000" on transmission.

Decoders return `none` for a field that is syntactically incorrect. Loops take fuel; every
iteration consumes an octet, so the octet count is always enough, and fuel that runs out before
the field ends gives `none`. A tuple reads only its own octets, so decoding is linear in the field.

The decoders read back what the encoders write for the routes `Encodable`, `LabeledEncodable` and
`WithdrawalEncodable` describe (`nlri_flatMap_encRoute`, `labeledNlri_flatMap_encLabeled`,
`labeledNlri_flatMap_encWithdrawal`).
-/

namespace Bgp2.Spec

/-- RFC 7911 §3: "the NLRI encoding MUST be extended by prepending the Path Identifier
field, which is of four octets". -/
def pathIdField : Bool → Bytes → Option (Option Nat × Bytes)
  | false, bs => some (none, bs)
  | true, a :: b :: c :: d :: r => some (some (be32 a b c d), r)
  | true, _ => none

/-- RFC 4271 §4.3 and RFC 7606 §5.3, extended by RFC 7911 §3: the field as
`<Path Identifier?, Length, Prefix>` tuples at an address width of `width` octets.
`none` when a tuple runs past the field or a Length exceeds `8 * width` bits. -/
def nlri (width : Nat) (addPath : Bool) : Nat → Bytes → Option (List Route)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
    match pathIdField addPath (b :: bs) with
    | some (pid, len :: rest) =>
      if 8 * width < len.toNat ∨ (rest.take (prefixOctets len.toNat)).length < prefixOctets len.toNat then none
      else (nlri width addPath fuel (rest.drop (prefixOctets len.toNat))).map
        (⟨pid, [], prefixOf width len.toNat (rest.take (prefixOctets len.toNat))⟩ :: ·)
    | _ => none

/-- RFC 8277 §2.2: the 20-bit Label of a 3-octet label field. Rsrv and S are ignored. -/
def labelValue (a b c : UInt8) : Nat := be24 a b c / 16

/-- RFC 8277 §2.2 (announcements, Multiple Labels Capability not used) and §2.4
(withdrawals): `<Path Identifier?, Length, 3-octet label field, Prefix>`, where Length is
24 plus the prefix length in bits. An announcement binds its one label; a withdrawal's
Compatibility field is ignored, so the label list is empty. `none` when a tuple runs past
the field, Length is below 24, or the prefix exceeds `8 * width` bits (RFC 7606 §5.3). -/
def labeledNlri (width : Nat) (addPath withdraw : Bool) : Nat → Bytes → Option (List Route)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
    match pathIdField addPath (b :: bs) with
    | some (pid, len :: l1 :: l2 :: l3 :: rest) =>
      if len.toNat < 24 ∨ 8 * width < len.toNat - 24 ∨
          (rest.take (prefixOctets (len.toNat - 24))).length < prefixOctets (len.toNat - 24) then none
      else (labeledNlri width addPath withdraw fuel
          (rest.drop (prefixOctets (len.toNat - 24)))).map
        (⟨pid, if withdraw then [] else [labelValue l1 l2 l3],
          prefixOf width (len.toNat - 24) (rest.take (prefixOctets (len.toNat - 24)))⟩ :: ·)
    | _ => none

/-- Octets of an optional Path Identifier field. -/
def encPathId : Option Nat → Bytes
  | none => []
  | some v => enc32 v

/-- RFC 4271 §4.3 with RFC 7911 §3: one unlabeled NLRI. -/
def encRoute (r : Route) : Bytes :=
  encPathId r.pathId ++ UInt8.ofNat r.pfx.len :: r.pfx.addr.take (prefixOctets r.pfx.len)

/-- RFC 8277 §2.2: a label field with Rsrv 0 and the S bit set. -/
def encLabel (label : Nat) : Bytes := enc24 (label * 16 + 1)

/-- RFC 8277 §2.2: one NLRI binding the label of `r` to its prefix. RFC 8277 §2, of the Multiple
Labels Capability: "Unless this Capability is sent on a given BGP session by both of that
session's BGP speakers, a SAFI-4 or SAFI-128 UPDATE message sent on that session from either
speaker MUST bind a prefix to only a single label and MUST use the encoding of Section 2.2." The
label field carries the route's one label, which `labeledNlri` reads back (`LabeledEncodable`,
`labeledNlri_encLabeled_append`). A route without exactly one label has no such encoding; for it
the field carries the first label in `r.labels`, or 0. -/
def encLabeled (r : Route) : Bytes :=
  encPathId r.pathId ++ UInt8.ofNat (24 + r.pfx.len) ::
    (encLabel (r.labels.headD 0) ++ r.pfx.addr.take (prefixOctets r.pfx.len))

/-- RFC 8277 §2.4: one withdrawal NLRI whose Compatibility field is `compat`. -/
def encWithdrawal (compat : Nat) (r : Route) : Bytes :=
  encPathId r.pathId ++ UInt8.ofNat (24 + r.pfx.len) ::
    (enc24 compat ++ r.pfx.addr.take (prefixOctets r.pfx.len))

/-- Routes `encRoute` represents at width `width`: a canonical prefix whose length fits the
one-octet Length field (always so at the IPv4 and IPv6 widths 4 and 16), a Path Identifier below
2^32 present exactly when ADD-PATH is in use, and no labels, since `nlri` binds none.
`nlri_flatMap_encRoute` reads such routes back. -/
def Encodable (width : Nat) (addPath : Bool) (r : Route) : Prop :=
  r.pfx.Canonical width ∧ r.pfx.len ≤ 255 ∧ r.pathId.isSome = addPath ∧
    (∀ v, r.pathId = some v → v < 4294967296) ∧ r.labels = []

/-- Routes `encLabeled` represents at width `width`: as for `Encodable`, except that the Length
field also counts the 24 bits of the label field (RFC 8277 §2.2), and the route has exactly one
label, below 2^20 (RFC 8277 §2.2: "The Label field is a 20-bit field"; `encLabel` of a larger
value wraps). `labeledNlri_flatMap_encLabeled` reads such routes back. -/
def LabeledEncodable (width : Nat) (addPath : Bool) (r : Route) : Prop :=
  r.pfx.Canonical width ∧ 24 + r.pfx.len ≤ 255 ∧ r.pathId.isSome = addPath ∧
    (∀ v, r.pathId = some v → v < 4294967296) ∧ ∃ l, r.labels = [l] ∧ l < 2 ^ 20

/-- Routes `encWithdrawal` represents at width `width`: as for `LabeledEncodable`, but with no
labels, since `labeledNlri` ignores the Compatibility field of a withdrawal (RFC 8277 §2.4).
`labeledNlri_flatMap_encWithdrawal` reads such routes back, whatever the Compatibility value. -/
def WithdrawalEncodable (width : Nat) (addPath : Bool) (r : Route) : Prop :=
  r.pfx.Canonical width ∧ 24 + r.pfx.len ≤ 255 ∧ r.pathId.isSome = addPath ∧
    (∀ v, r.pathId = some v → v < 4294967296) ∧ r.labels = []

/-! ## Round trips: the decoders read back what the encoders write -/

/-- `pathIdField` reads back the Path Identifier `encPathId` writes, when path-ID presence
agrees with ADD-PATH and any path ID is below 2^32. -/
theorem pathIdField_encPathId {addPath : Bool} {pid : Option Nat} (h : pid.isSome = addPath)
    (hv : ∀ v, pid = some v → v < 4294967296) (rest : Bytes) :
    pathIdField addPath (encPathId pid ++ rest) = some (pid, rest) := by
  cases pid with
  | none => subst h; rfl
  | some v => subst h; simp [encPathId, enc32, pathIdField, be32_enc (hv v rfl)]

/-- `nlri` reads one encoded route off the front of the field and continues with the rest,
for an encodable route: canonical prefix, `24 + length ≤ 255`, path-ID presence agreeing
with ADD-PATH, path IDs below 2^32, and no labels. -/
theorem nlri_encRoute_append {width : Nat} {addPath : Bool} {r : Route}
    (h : Encodable width addPath r) (fuel : Nat) (rest : Bytes) :
    nlri width addPath (fuel + 1) (encRoute r ++ rest) =
      (nlri width addPath fuel rest).map (r :: ·) := by
  obtain ⟨pid, labels, p⟩ := r
  obtain ⟨hc, hlen, hpa, hpv, hl⟩ := h
  simp only at hc hlen hpa hpv hl
  subst hl
  have hm : min (prefixOctets p.len) p.addr.length = prefixOctets p.len :=
    Nat.min_eq_left (prefixOctets_le hc)
  have hk : (p.addr.take (prefixOctets p.len)).length = prefixOctets p.len := by simp [hm]
  have hb : (UInt8.ofNat p.len).toNat = p.len := by simp; omega
  have hw : ¬ 8 * width < p.len := by have := hc.len_le; omega
  cases pid with
  | none =>
    subst hpa
    simp [encRoute, encPathId, nlri, pathIdField, hb, hw, hm, List.take_left' hk,
      List.drop_left' hk, prefixOf_canonical hc]
  | some v =>
    subst hpa
    simp [encRoute, encPathId, enc32, nlri, pathIdField, be32_enc (hpv v rfl), hb, hw, hm,
      List.take_left' hk, List.drop_left' hk, prefixOf_canonical hc]

/-- `nlri` reads back a field of encoded routes, given at least one unit of fuel per route. -/
theorem nlri_flatMap_encRoute {width : Nat} {addPath : Bool} :
    ∀ {rs : List Route} {fuel : Nat}, (∀ r ∈ rs, Encodable width addPath r) → rs.length ≤ fuel →
      nlri width addPath fuel (rs.flatMap encRoute) = some rs
  | [], fuel, _, _ => by cases fuel <;> rfl
  | _ :: _, 0, _, hf => by simp at hf
  | r :: rs, fuel + 1, h, hf => by
    rw [List.flatMap_cons, nlri_encRoute_append (h r (by simp)),
      nlri_flatMap_encRoute (fun r' hr' => h r' (by simp [hr'])) (by simpa using hf)]
    rfl

/-- `labeledNlri` reads one encoded labeled route off the front of the field, with its one label,
and continues with the rest, for a labeled-encodable route: canonical prefix,
`24 + length ≤ 255`, path-ID presence agreeing with ADD-PATH, path IDs below 2^32,
and exactly one label below 2^20. -/
theorem labeledNlri_encLabeled_append {width : Nat} {addPath : Bool} {r : Route}
    (h : LabeledEncodable width addPath r) (fuel : Nat) (rest : Bytes) :
    labeledNlri width addPath false (fuel + 1) (encLabeled r ++ rest) =
      (labeledNlri width addPath false fuel rest).map (r :: ·) := by
  obtain ⟨pid, labels, p⟩ := r
  obtain ⟨hc, hlen, hpa, hpv, l, hl, hlt⟩ := h
  simp only at hc hlen hpa hpv hl
  subst hl
  have hm : min (prefixOctets p.len) p.addr.length = prefixOctets p.len :=
    Nat.min_eq_left (prefixOctets_le hc)
  have hk : (p.addr.take (prefixOctets p.len)).length = prefixOctets p.len := by simp [hm]
  have hw : ¬ 8 * width < p.len := by have := hc.len_le; omega
  have h24 : ¬ 24 + p.len < 24 := by omega
  obtain ⟨n, hn, hnv⟩ : ∃ n : UInt8, UInt8.ofNat (24 + p.len) = n ∧ n.toNat = 24 + p.len :=
    ⟨_, rfl, by simp; omega⟩
  obtain ⟨a, b, c, he, hv⟩ : ∃ a b c, encLabel l = [a, b, c] ∧ labelValue a b c = l :=
    ⟨_, _, _, rfl, by rw [labelValue, be24_enc (by omega)]; omega⟩
  simp only [encLabeled, List.headD_cons, he, hn]
  cases pid with
  | none =>
    subst hpa
    simp [encPathId, labeledNlri, pathIdField, hnv, h24, hw, hm, hv, List.take_left' hk,
      List.drop_left' hk, prefixOf_canonical hc]
  | some v =>
    subst hpa
    simp [encPathId, enc32, labeledNlri, pathIdField, be32_enc (hpv v rfl), hnv, h24, hw, hm, hv,
      List.take_left' hk, List.drop_left' hk, prefixOf_canonical hc]

/-- `labeledNlri` reads back a field of encoded labeled routes, given at least one unit of fuel
per route. -/
theorem labeledNlri_flatMap_encLabeled {width : Nat} {addPath : Bool} :
    ∀ {rs : List Route} {fuel : Nat}, (∀ r ∈ rs, LabeledEncodable width addPath r) →
      rs.length ≤ fuel → labeledNlri width addPath false fuel (rs.flatMap encLabeled) = some rs
  | [], fuel, _, _ => by cases fuel <;> rfl
  | _ :: _, 0, _, hf => by simp at hf
  | r :: rs, fuel + 1, h, hf => by
    rw [List.flatMap_cons, labeledNlri_encLabeled_append (h r (by simp)),
      labeledNlri_flatMap_encLabeled (fun r' hr' => h r' (by simp [hr'])) (by simpa using hf)]
    rfl

/-- `labeledNlri` reads one encoded withdrawal off the front of the field, whatever its
Compatibility value, and continues with the rest, for a withdrawal-encodable route:
canonical prefix, `24 + length ≤ 255`, path-ID presence agreeing with ADD-PATH,
path IDs below 2^32, and no labels. -/
theorem labeledNlri_encWithdrawal_append {width : Nat} {addPath : Bool} {r : Route}
    (h : WithdrawalEncodable width addPath r) (compat fuel : Nat) (rest : Bytes) :
    labeledNlri width addPath true (fuel + 1) (encWithdrawal compat r ++ rest) =
      (labeledNlri width addPath true fuel rest).map (r :: ·) := by
  obtain ⟨pid, labels, p⟩ := r
  obtain ⟨hc, hlen, hpa, hpv, hl⟩ := h
  simp only at hc hlen hpa hpv hl
  subst hl
  have hm : min (prefixOctets p.len) p.addr.length = prefixOctets p.len :=
    Nat.min_eq_left (prefixOctets_le hc)
  have hk : (p.addr.take (prefixOctets p.len)).length = prefixOctets p.len := by simp [hm]
  have hw : ¬ 8 * width < p.len := by have := hc.len_le; omega
  have h24 : ¬ 24 + p.len < 24 := by omega
  obtain ⟨n, hn, hnv⟩ : ∃ n : UInt8, UInt8.ofNat (24 + p.len) = n ∧ n.toNat = 24 + p.len :=
    ⟨_, rfl, by simp; omega⟩
  obtain ⟨a, b, c, he⟩ : ∃ a b c, enc24 compat = [a, b, c] := ⟨_, _, _, rfl⟩
  simp only [encWithdrawal, he, hn]
  cases pid with
  | none =>
    subst hpa
    simp [encPathId, labeledNlri, pathIdField, hnv, h24, hw, hm, List.take_left' hk,
      List.drop_left' hk, prefixOf_canonical hc]
  | some v =>
    subst hpa
    simp [encPathId, enc32, labeledNlri, pathIdField, be32_enc (hpv v rfl), hnv, h24, hw, hm,
      List.take_left' hk, List.drop_left' hk, prefixOf_canonical hc]

/-- `labeledNlri` reads back a field of encoded withdrawals, given at least one unit of fuel per
route. -/
theorem labeledNlri_flatMap_encWithdrawal {width : Nat} {addPath : Bool} (compat : Nat) :
    ∀ {rs : List Route} {fuel : Nat}, (∀ r ∈ rs, WithdrawalEncodable width addPath r) →
      rs.length ≤ fuel →
        labeledNlri width addPath true fuel (rs.flatMap (encWithdrawal compat)) = some rs
  | [], fuel, _, _ => by cases fuel <;> rfl
  | _ :: _, 0, _, hf => by simp at hf
  | r :: rs, fuel + 1, h, hf => by
    rw [List.flatMap_cons, labeledNlri_encWithdrawal_append (h r (by simp)),
      labeledNlri_flatMap_encWithdrawal compat (fun r' hr' => h r' (by simp [hr']))
        (by simpa using hf)]
    rfl

end Bgp2.Spec
