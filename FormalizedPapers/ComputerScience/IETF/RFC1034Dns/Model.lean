/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`dnsrocks/db/answer.go`, `dnsrocks/db/ns.go`, `dnsrocks/db/db.go`,
`dnsrocks/dnsserver/handler.go`, `dnsrocks/fbserver/serve_mux.go`,
`dnsrocks/dnsdata/data.go` (https://github.com/meta/dns, commit 943c50fe80340760c44aeeb0d3460e527cbc5339):
Copyright (c) Meta Platforms, Inc. and affiliates.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Basic

/-!
FBDNS (dnsrocks) response decision, transcribed from meta/dns `dnsrocks/` at commit
`943c50fe8034`: `db/answer.go` (`IsAuthoritative`, `FindAnswer`, `FindSOA`), `db/ns.go`
(`GetNs`), `db/db.go` (`ForEachResourceRecord`), `dnsserver/handler.go`
(`ServeDNSWithRCODE`, `chaseCNAME`), `fbserver/serve_mux.go`, and the `dnsrocks-data` row
writers in `dnsdata/data.go` (`getdomLine`, `compileRR`). The miekg/dns wire codec,
key encoding, row decoding, the response cache and the additional section are abstracted. Rows omit the TAI64 `ttd` timestamp, which dnsrocks writes as zero and
never reads (see `Row`).
-/

namespace Dns

/-- A location ID (`db.ID`); `zeroId` is the default location (`db.ZeroID`). -/
abbrev LocId := List UInt8

/-- The default location, `db.ZeroID`. -/
def zeroId : LocId := [0, 0]

/-- One database row. `key` is the owner without a leading `*` label and `wild` the `*`/`+`
marker of a wildcard row (`dnsdata/data.go` `getdom`, `putrrhead`); `loc` is `zeroId` for
location-independent rows. The row format's 8-byte TAI64 `ttd` field (answer.go:142), which
tinydns uses for start and expiry times, is omitted because dnsrocks never acts on it:
`dnsrocks-data` never parses a line's timestamp field (`// f[3] ignored`, data.go:1001) and
writes `ttd` as zero (`putrrhead`, data.go:1774); `ExtractRRFromRow`, which decodes every row
the server reads, skips it (answer.go:185-188). Every row is therefore served at any time with
its stored `ttl` (answer.go:93, 344; ns.go:40; wrs.go:60, 124). -/
structure Row where
  /-- The location the row is written for. -/
  loc : LocId
  /-- The owner key, without the leading `*` label of a wildcard row. -/
  key : Name
  /-- Whether the row carries the wildcard marker (`*`, or `+` for a location row). -/
  wild : Bool
  /-- The TYPE (`RRType`). -/
  rtype : UInt16
  /-- The stored TTL, served as is. -/
  ttl : Nat
  /-- The RDATA. -/
  data : RData
deriving DecidableEq, Repr

/-- A database, as a list of rows. -/
abbrev Store := List Row

/-- The record a row stands for. -/
def Row.toRR (r : Row) : RR :=
  { owner := if r.wild then star :: r.key else r.key, rtype := r.rtype, ttl := r.ttl, data := r.data }

/-- The record built from a row for an answer owned by `owner` (`dns.RR_Header{Name: ...}`). -/
def Row.answerAs (owner : Name) (r : Row) : RR :=
  { owner := owner, rtype := r.rtype, ttl := r.ttl, data := r.data }

/-- Whether the data compiler's dedicated line for this type runs `getdom`, which turns a `*.`
owner prefix into the wildcard marker: the A/AAAA (`+`, `=`), CNAME (`C`), TXT (`'`), SVCB (`B`)
and HTTPS (`H`) lines do (data.go:998, 1050, 1285, 1351, 1504). The SOA (`Z`, `.`), NS (`&`), MX
(`@`), SRV (`S`), PTR (`^`) and generic (`:`) lines keep the owner as written and pass `false` to
`putrrhead` (data.go:796/829, 933/968, 1127/1154, 1221/1246, 1318/1339, 1392/1416). -/
def getdomLine (t : UInt16) : Bool :=
  decide (t = RRType.A) || decide (t = RRType.AAAA) || decide (t = RRType.CNAME) ||
    decide (t = RRType.TXT) || decide (t = RRType.SVCB) || decide (t = RRType.HTTPS)

/-- `dnsrocks-data` placement of one record for location `loc`, its owner in canonical
presentation (nonempty labels without `.`, no trailing dot). `viaGetdom` says whether the line
that writes it runs `getdom`: `getdomLine` for the type's dedicated line, `false` for a generic
`:` line and for the address records `&`, `@` and `S` lines derive (data.go:915-916, 1106,
1196). With `getdom`, a `*.` text prefix becomes the wildcard marker under the parent key
(`getdom`, data.go:1571-1578; `putrrhead`, 1743-1776); the root asterisk `*` has no such prefix
and stays plain. Otherwise the row is plain under the whole owner, `*` labels included
(`putdom`, 1599-1617). The spelling `*.` (a trailing dot) is outside this domain: on a `getdom`
line `dnsrocks-data` compiles it to a wildcard row under the root key, while as a `Name` it is the
same as `*` and compiles plain; a `Name` does not keep the source spelling. -/
def compileRR (loc : LocId) (viaGetdom : Bool) (r : RR) : Row :=
  match viaGetdom, r.owner with
  | true, l :: m :: k =>
    if l = star then ⟨loc, m :: k, true, r.rtype, r.ttl, r.data⟩
    else ⟨loc, r.owner, false, r.rtype, r.ttl, r.data⟩
  | _, _ => ⟨loc, r.owner, false, r.rtype, r.ttl, r.data⟩

/-- Rows under one key (`DBI.ForEach`). -/
def keyRows (s : Store) (loc : LocId) (k : Name) : List Row :=
  s.filter fun r => decide (r.loc = loc) && decide (r.key = k)

/-- The location key, unless it is the default, then the default key
(`ForEachResourceRecord`, db.go:312-336; the same pair of scans in `FindAnswer`). -/
def lookupRows (s : Store) (loc : LocId) (k : Name) : List Row :=
  (if loc = zeroId then [] else keyRows s loc k) ++ keyRows s zeroId k

/-- Rows visible from `loc`, in lookup order. -/
def view (s : Store) (loc : LocId) : List Row :=
  (if loc = zeroId then [] else s.filter fun r => decide (r.loc = loc)) ++
    s.filter fun r => decide (r.loc = zeroId)

/-- The authoritative data served to clients mapped to `loc`. -/
def zoneOf (s : Store) (loc : LocId) : Zone := (view s loc).map Row.toRR

/-! ### `IsAuthoritative` (answer.go:209-262) -/

/-- `parseResult` (answer.go:212-226): wildcard rows fail `ExtractRRFromRow(_, false)`. -/
def scanAuth (rows : List Row) (ns auth : Bool) : Bool × Bool :=
  rows.foldl (fun acc r => if r.wild then acc
    else (acc.1 || decide (r.rtype = RRType.NS), acc.2 || decide (r.rtype = RRType.SOA))) (ns, auth)

/-- The walk from `q` towards the root. `ns` and `auth` accumulate across iterations; the loop
stops at the first name with NS rows, or at the root. -/
def authWalk (s : Store) (loc : LocId) : Name → Bool → Bool → Bool × Bool × Name
  | q, ns, auth =>
    let p := if loc ≠ zeroId then scanAuth (keyRows s loc q) ns auth else (ns, auth)
    let p := if !p.2 || !p.1 then scanAuth (keyRows s zeroId q) p.1 p.2 else p
    if p.1 then (p.1, p.2, q)
    else match q with
      | [] => (p.1, p.2, q)
      | _ :: t => authWalk s loc t p.1 p.2

/-- `(ns, auth, zoneCut)`. -/
def isAuthoritative (s : Store) (loc : LocId) (q : Name) : Bool × Bool × Name :=
  authWalk s loc q false false

/-! ### `FindAnswer` (answer.go:57-119, 265-330) -/

/-- `dnsLabelWildsafe` (answer.go:124-138): lowercase letters, digits, `-` and `_`. -/
def wildsafe (l : Label) : Bool :=
  l.all fun c => (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) || decide (c = 45) || decide (c = 95)

/-- Rows `parseResult` copies for `qtype` (answer.go:76). -/
def selects (qtype t : UInt16) : Bool :=
  decide (t = RRType.CNAME) || decide (t = qtype) || decide (qtype = RRType.ANY)

/-- The label loop of `FindAnswer`: exact rows of `q` first, then wildcard rows of each ancestor
up to `control`, while the stripped label is wildsafe. `some rows` means `recordFound`, with
the selected rows; `none` means NXDOMAIN. -/
def findWalk (s : Store) (loc : LocId) (control : Name) (qtype : UInt16) :
    Name → Bool → Option (List Row)
  | q, wild =>
    let rows := (lookupRows s loc q).filter (·.wild == wild)
    if !rows.isEmpty then some (rows.filter (selects qtype ·.rtype))
    else if q = control then none
    else match q with
      | [] => none
      | l :: t => if wildsafe l then findWalk s loc control qtype t true else none

/-- Weighted random sampling of address records (wrs.go): `sample maxAns rows`. -/
abbrev Sampler := Nat → List RR → List RR

/-- The order `FindAnswer` emits records in: others as found, then the sampled A and AAAA
records (answer.go:80-100, 298-310). -/
def arrange (sample : Sampler) (maxAns : Nat) (rrs : List RR) : List RR :=
  rrs.filter (fun r => !(decide (r.rtype = RRType.A) || decide (r.rtype = RRType.AAAA))) ++
    sample maxAns (rrs.filter fun r => decide (r.rtype = RRType.A)) ++
    sample maxAns (rrs.filter fun r => decide (r.rtype = RRType.AAAA))

/-- Answer records and RCODE of `FindAnswer`; storage and decoding errors are not modeled. -/
def findAnswer (sample : Sampler) (maxAns : Nat) (s : Store) (loc : LocId) (control q : Name)
    (qtype : UInt16) : List RR × Nat :=
  match findWalk s loc control qtype q false with
  | some rows => (arrange sample maxAns (rows.map (Row.answerAs q)), RCode.noError)
  | none => ([], RCode.nxDomain)

/-- `FindSOA` (answer.go:333-359): the first SOA row of the zone cut, TTL as stored. -/
def findSoa (s : Store) (loc : LocId) (cut : Name) : List RR :=
  (((lookupRows s loc cut).filter fun r => !r.wild && decide (r.rtype = RRType.SOA)).take 1).map
    (Row.answerAs cut)

/-- `GetNs` (ns.go:26-54). -/
def getNs (s : Store) (loc : LocId) (cut : Name) : List RR :=
  ((lookupRows s loc cut).filter fun r => !r.wild && decide (r.rtype = RRType.NS)).map
    (Row.answerAs cut)

/-! ### `ServeDNSWithRCODE` (handler.go:324-612) -/

/-- Server configuration: CNAME chasing, its hop budget and the answer limit. -/
structure Config where
  /-- `-cname-chasing` (default false). -/
  cnameChasing : Bool
  /-- `-max-cname-hops` (default 10); negative values are outside the model. -/
  maxHops : Nat
  /-- From `maxAnswerHandler`, at least 1 (maxanswer.go:36-48); default 1. -/
  maxAns : Nat

/-- A query: its QNAME and QTYPE, and whether it carries ECS. -/
structure Query where
  /-- The QNAME. -/
  qname : Name
  /-- The QTYPE. -/
  qtype : UInt16
  /-- The query carries an EDNS Client Subnet option. -/
  ecs : Bool

/-- `selectLocation` (handler.go:263-320), abstracted: the location chosen for a name and the
ECS scope it leaves in the option; `none` is an error or a nil location. For the query name,
`serve` turns `none` into a silent SERVFAIL (378-393). For a CNAME target, `chaseCNAME` returns
an error on both (152-163) and the chasing loop breaks on it (543-547), sending the answer so far,
so `chaseHop` stops. -/
abbrev Selector := Name → Option (LocId × Nat)

/-- What the handler chain does with a query. `serveMux` ignores the returned RCODE
(serve_mux.go:33-43), so `silent` sends no message at all. -/
inductive Outcome where
  | reply (rcode : Nat) (aa : Bool) (answer authority : List RR)
  | silent (rcode : Nat)
  | panic
deriving DecidableEq, Repr

/-- Result of `chaseCNAME` (handler.go:130-195). -/
inductive Hop where
  | stop
  | records (rrs : List RR)

/-- One `chaseCNAME` call for `target`: stop without a location (a selection error or a nil
location makes `chaseCNAME` return an error, handler.go:152-163, and the loop break, 543-547,
keeping the records so far), on an ECS scope change (165-172) or outside an authoritative zone
(181-185); otherwise the `FindAnswer` records at the zone cut, without their RCODE (188). -/
def chaseHop (cfg : Config) (sample : Sampler) (s : Store) (sel : Selector) (q : Query)
    (scope0 : Nat) (target : Name) : Hop :=
  match sel target with
  | none => .stop
  | some (loc, scope) =>
    if q.ecs && scope != scope0 then .stop
    else
      let (_, auth, cut) := isAuthoritative s loc target
      if !auth then .stop
      else .records (findAnswer sample cfg.maxAns s loc cut target q.qtype).1

/-- The chasing loop (handler.go:514-548). `fuel` is `maxCNAMEHops - iterCount`; `none` is a
detected cycle, answered with `return dns.RcodeServerFailure, nil`. -/
def chaseLoop (cfg : Config) (sample : Sampler) (s : Store) (sel : Selector) (q : Query)
    (scope0 : Nat) : Nat → List RR → List RR → Option (List RR)
  | fuel, answer, [r] =>
    if !decide (r.rtype = RRType.CNAME) then some answer
    else match fuel, r.data with
      | 0, _ => some answer
      | f + 1, .target t =>
        if answer.any (fun x => decide (x.owner = t)) then none
        else match chaseHop cfg sample s sel q scope0 t with
          | .stop => some answer
          | .records rrs => chaseLoop cfg sample s sel q scope0 f (answer ++ rrs) rrs
      | _ + 1, _ => some answer
  | _, answer, _ => some answer

/-- The decision for one name before chasing (handler.go:457-509): REFUSED, the DS rewalk from
the parent (handler.go:486-493), a referral, or `FindAnswer` at the zone cut. -/
inductive Step where
  | refused
  | referral (cut : Name)
  | answer (cut : Name) (rrs : List RR) (rcode : Nat)
  | panic
deriving DecidableEq, Repr

/-- The decision for `q` and `qtype` at location `loc`: REFUSED when the walk finds neither NS
nor SOA; for DS when it stops at a delegation, the walk again from the parent (a panic at the
root); a referral when the result is not authoritative; otherwise `FindAnswer` at the zone cut. -/
def step (sample : Sampler) (maxAns : Nat) (s : Store) (loc : LocId) (q : Name) (qtype : UInt16) :
    Step :=
  let (ns, auth, cut) := isAuthoritative s loc q
  if !ns && !auth then .refused
  else
    let rewalk : Option (Bool × Name) :=
      if !auth && decide (qtype = RRType.DS) then
        -- `packedQName[packedQName[0]+1:]` of the root is empty; `zoneCut[0]` then panics
        match q with
        | [] => none
        | _ :: parent => some ((isAuthoritative s loc parent).2.1, (isAuthoritative s loc parent).2.2)
      else some (auth, cut)
    match rewalk with
    | none => .panic
    | some (auth, cut) =>
      if !auth then .referral cut
      else
        let (ans, rcode) := findAnswer sample maxAns s loc cut q qtype
        .answer cut ans rcode

/-- The handler chain's outcome for `q` (handler.go:378-393, 557-611): `silent` SERVFAIL without a
location; REFUSED; the `step` panic; a referral with the cut's NS records; or the answer at the
zone cut, chased when `cfg.cnameChasing` is set, the query has no ECS option or its scope is 0,
and QTYPE is neither CNAME nor `*`, with the SOA in the authority section only when the answer is
empty. A detected CNAME loop is `silent` SERVFAIL. -/
def serve (cfg : Config) (sample : Sampler) (s : Store) (sel : Selector) (q : Query) : Outcome :=
  match sel q.qname with
  | none => .silent RCode.servFail
  | some (loc, scope0) =>
    match step sample cfg.maxAns s loc q.qname q.qtype with
    | .refused => .reply RCode.refused false [] []
    | .panic => .panic
    | .referral cut => .reply RCode.noError false [] (getNs s loc cut)
    | .answer cut ans rcode =>
      let chased :=
        if cfg.cnameChasing && (!q.ecs || scope0 == 0) && !decide (q.qtype = RRType.CNAME) &&
            !decide (q.qtype = RRType.ANY) then chaseLoop cfg sample s sel q scope0 cfg.maxHops ans ans
        else some ans
      match chased with
      | none => .silent RCode.servFail
      | some ans => .reply rcode true ans (if ans.isEmpty then findSoa s loc cut else [])

end Dns
